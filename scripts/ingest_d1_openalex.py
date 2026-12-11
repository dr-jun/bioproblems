#!/usr/bin/env python3
"""
High-speed OpenAlex Life & Health Sciences biomedical open-question ingester for Cloudflare D1.

Queries OpenAlex polite pool (domains/1 Life Sciences & domains/4 Health Sciences) for
DOI-anchored primary papers with explicit open/unanswered/unresolved questions in their
reconstructed author abstracts, filters strictly for genuine biomedical relevance, deduplicates
against existing live D1 records, streams bulk SQL batches into Cloudflare D1 (bioproblems-db),
and rebuilds the FTS5 search index and precomputed meta stats.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import queue
import re
import sys
import tempfile
import threading
import time
import urllib.parse
import urllib.request
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import sync_d1  # noqa: E402
import ingest_d1_biomedical as bio  # noqa: E402

OPENALEX_QUERIES: list[tuple[str, str]] = [
    ("stem-cells", '"stem cell" OR organoid OR pluripotent OR hematopoietic OR reprogramming'),
    ("pharmacology", 'pharmacokinetic OR pharmacodynamic OR "drug resistance" OR antibiotic OR inhibitor OR chemotherapy'),
    ("development", 'morphogenesis OR morphogen OR embryo OR gastrulation OR epithelial OR organogenesis'),
    ("immunology", 'immune OR "T cell" OR antibody OR antigen OR cytokine OR macrophage OR immunotherapy'),
    ("physiology", 'cardiac OR arrhythmia OR circadian OR hemodynamic OR insulin OR glucose OR renal OR hepatic'),
    ("epidemiology", 'epidemic OR epidemiological OR pandemic OR outbreak OR transmission OR vaccination OR malaria'),
    ("evolution", 'evolutionary OR speciation OR phylogenetic OR "population genetics" OR microbiome OR biodiversity'),
]


def reconstruct_abstract(inv_idx: dict[str, list[int]] | None) -> str:
    if not inv_idx or not isinstance(inv_idx, dict):
        return ""
    max_pos = 0
    for positions in inv_idx.values():
        if positions:
            m = max(positions)
            if m > max_pos:
                max_pos = m
    if max_pos <= 0 or max_pos > 4000:
        return ""
    words = [""] * (max_pos + 1)
    for word, positions in inv_idx.items():
        for pos in positions:
            if 0 <= pos <= max_pos:
                words[pos] = word
    return bio.clean_ws(" ".join(w for w in words if w))


def fetch_openalex_page(disc_search: str, page: int = 1) -> tuple[list[dict], int]:
    open_filter = '"open question"|"open problem"|"unanswered question"|"remains unknown"|"remains unclear"|"remains elusive"|"poorly understood"|"remains unresolved"'
    params = urllib.parse.urlencode({
        "filter": (
            f"abstract.search:{open_filter},"
            "has_abstract:true,has_doi:true,is_retracted:false,"
            "publication_year:2010-2026,"
            "primary_topic.domain.id:https://openalex.org/domains/1|https://openalex.org/domains/4"
        ),
        "search": disc_search,
        "per-page": 200,
        "page": page,
        "select": "id,doi,title,publication_year,abstract_inverted_index,authorships,primary_location,ids",
        "mailto": "dr-jun@users.noreply.github.com",
    })
    url = f"https://api.openalex.org/works?{params}"
    last_exc: Exception | None = None
    for attempt in range(4):
        try:
            req = urllib.request.Request(
                url,
                headers={"User-Agent": "BioProblemsWorkbench/1.0 (https://bioproblems.org; mailto:dr-jun@users.noreply.github.com)"},
            )
            with urllib.request.urlopen(req, timeout=30) as resp:
                data = json.loads(resp.read().decode("utf-8"))
            rows = data.get("results") or []
            total = int((data.get("meta") or {}).get("count") or 0)
            return rows, total
        except Exception as exc:
            last_exc = exc
            if attempt < 3:
                time.sleep(1.5 * (attempt + 1))
    assert last_exc is not None
    raise last_exc


def openalex_to_epmc_like(work: dict) -> dict | None:
    title = bio.clean_ws(work.get("title") or "").rstrip(".")
    abstract = reconstruct_abstract(work.get("abstract_inverted_index"))
    if len(title) < 12 or len(abstract) < 180:
        return None
    doi_raw = (work.get("doi") or "").strip()
    doi = re.sub(r"^https?://(dx\.)?doi\.org/", "", doi_raw, flags=re.I).strip() or None
    if not doi:
        return None
    ids = work.get("ids") or {}
    pmid_raw = str(ids.get("pmid") or "")
    m_pm = re.search(r"(\d+)$", pmid_raw)
    pmid = m_pm.group(1) if m_pm else None

    authors = []
    for auth in (work.get("authorships") or [])[:6]:
        name = bio.clean_ws(((auth or {}).get("author") or {}).get("display_name") or "")
        if name:
            authors.append({"fullName": name})

    src = ((work.get("primary_location") or {}).get("source") or {})
    journal = bio.clean_ws(src.get("display_name") or "OpenAlex Life & Health Sciences")
    year = int(work.get("publication_year") or 2024)

    return {
        "title": title,
        "abstractText": abstract,
        "doi": doi,
        "pmid": pmid,
        "pmcid": None,
        "pubYear": str(year),
        "authorList": {"author": authors},
        "journalTitle": journal,
        "source": "OPENALEX",
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--db", default="bioproblems-db")
    parser.add_argument("--target", type=int, default=106000)
    parser.add_argument("--per-discipline-cap", type=int, default=10500)
    parser.add_argument("--pages-per-disc", type=int, default=25, help="200 works/page")
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--batch-size", type=int, default=2500)
    args = parser.parse_args()

    wrangler = sync_d1.find_wrangler()
    today = datetime.now(timezone.utc).strftime("%Y-%m-%d")

    print("Querying current live D1 state for OpenAlex top-up...", flush=True)
    disc_rows = sync_d1.run_d1_json(
        wrangler, args.db, "SELECT discipline, COUNT(*) AS cnt FROM problems GROUP BY discipline;", remote=True
    )
    disc_counts: dict[str, int] = {d_id: 0 for d_id, _, _ in bio.DISC_RULES}
    for r in disc_rows:
        disc_counts[r["discipline"]] = int(r["cnt"])
    start_total = sum(disc_counts.values())
    print(f"Live D1 starting total: {start_total:,d} | target: {args.target:,d}", flush=True)
    if start_total >= args.target:
        return 0

    existing_ids: set[str] = set()
    seen_dois: set[str] = set()
    seen_titles: set[str] = set()
    offset = 0
    while True:
        rows = sync_d1.run_d1_json(
            wrangler, args.db, f"SELECT id, doi, title FROM problems LIMIT 20000 OFFSET {offset};", remote=True
        )
        if not rows:
            break
        for r in rows:
            existing_ids.add(r["id"])
            if r.get("doi"):
                seen_dois.add(str(r["doi"]).strip().lower())
            if r.get("title"):
                seen_titles.add(bio.norm_title(str(r["title"])))
        offset += len(rows)
        if len(rows) < 20000:
            break
    print(f"Loaded dedup sets: {len(existing_ids):,d} IDs, {len(seen_dois):,d} DOIs.", flush=True)

    lock = threading.Lock()
    upload_q: queue.Queue[tuple[list[str], list[str]] | None] = queue.Queue(maxsize=6)
    buf_probs: list[str] = []
    buf_cross: list[str] = []
    stats = {"accepted": 0, "uploaded": 0, "errors": 0}
    stop_event = threading.Event()

    def uploader_worker(tmpdir: Path) -> None:
        batch_num = 0
        while True:
            item = upload_q.get()
            if item is None:
                upload_q.task_done()
                break
            probs, crosses = item
            batch_num += 1
            fp = tmpdir / f"oa_{batch_num:04d}.sql"
            fp.write_text("\n".join(probs + crosses) + "\n", encoding="utf-8")
            mb = fp.stat().st_size / 1024 / 1024
            try:
                t0 = time.time()
                sync_d1.run_d1_file(wrangler, args.db, fp, remote=True)
                dt = time.time() - t0
                stats["uploaded"] += len(probs)
                print(
                    f"  [D1 UPLOAD #{batch_num:03d}] +{len(probs):,d} rows ({mb:.2f} MB) in {dt:.1f}s | live_est={start_total + stats['uploaded']:,d}",
                    flush=True,
                )
            except Exception as exc:
                stats["errors"] += 1
                print(f"  [D1 UPLOAD #{batch_num:03d}] WARN: {exc}", file=sys.stderr, flush=True)
            finally:
                try:
                    fp.unlink()
                except OSError:
                    pass
                upload_q.task_done()

    def flush_locked(force: bool = False) -> None:
        if len(buf_probs) >= args.batch_size or (force and buf_probs):
            upload_q.put((list(buf_probs), list(buf_cross)))
            buf_probs.clear()
            buf_cross.clear()

    def fetch_disc(disc: str, search_str: str) -> None:
        for page in range(1, min(args.pages_per_disc, 50) + 1):
            if stop_event.is_set():
                break
            with lock:
                if start_total + stats["accepted"] >= args.target:
                    stop_event.set()
                    break
                if disc_counts[disc] >= args.per_discipline_cap:
                    break
            try:
                works, total_hits = fetch_openalex_page(search_str, page)
            except Exception as exc:
                print(f"  [OA {disc:13s} p{page:02d}] WARN: {exc}", file=sys.stderr, flush=True)
                break
            if not works:
                break

            page_kept = 0
            for w in works:
                if stop_event.is_set():
                    break
                pseudo = openalex_to_epmc_like(w)
                if not pseudo:
                    continue
                doi = pseudo["doi"].lower()
                tnorm = bio.norm_title(pseudo["title"])
                with lock:
                    if start_total + stats["accepted"] >= args.target:
                        stop_event.set()
                        break
                    if tnorm in seen_titles or doi in seen_dois:
                        continue
                    built = bio.build_sql_pair(pseudo, disc, existing_ids, today)
                    if not built:
                        continue
                    prob_sql, cross_sqls, assigned_disc = built
                    if disc_counts[assigned_disc] >= args.per_discipline_cap:
                        continue
                    seen_titles.add(tnorm)
                    seen_dois.add(doi)
                    disc_counts[assigned_disc] += 1
                    stats["accepted"] += 1
                    page_kept += 1
                    buf_probs.append(prob_sql)
                    buf_cross.extend(cross_sqls)
                    if len(buf_probs) >= args.batch_size:
                        flush_locked(force=False)

            if page == 1 or page % 5 == 0 or page_kept == 0:
                print(
                    f"  [OA {disc:13s} p{page:02d}/{args.pages_per_disc:02d}] hits={total_hits:6,d} kept=+{page_kept:3d} | total_accepted={stats['accepted']:6,d} ({disc}={disc_counts[disc]:,d})",
                    flush=True,
                )
            time.sleep(0.15)

    with tempfile.TemporaryDirectory(prefix="bp-oa-ingest-") as tmpdir_str:
        tmpdir = Path(tmpdir_str)
        up_thread = threading.Thread(target=uploader_worker, args=(tmpdir,), daemon=True)
        up_thread.start()

        with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as ex:
            futs = [ex.submit(fetch_disc, d, s) for d, s in OPENALEX_QUERIES]
            for f in concurrent.futures.as_completed(futs):
                try:
                    f.result()
                except Exception as exc:
                    print(f"OA worker error: {exc}", file=sys.stderr, flush=True)

        with lock:
            flush_locked(force=True)
        upload_q.put(None)
        upload_q.join()
        up_thread.join()

    print(
        f"\nOpenAlex top-up complete: accepted={stats['accepted']:,d}, uploaded={stats['uploaded']:,d}, errors={stats['errors']}.",
        flush=True,
    )
    sync_d1.refresh_meta_and_fts(wrangler, args.db, remote=True, rebuild_fts=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
