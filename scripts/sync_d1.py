#!/usr/bin/env python3
"""
Sync curated problems/*.json + catalog/harvested/*.jsonl into Cloudflare D1 (bioproblems-db),
rebuild FTS5 full-text search index, and refresh precomputed meta stats.
"""
from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
WRANGLER_CANDIDATES = [
    "/Users/kang/.npm/_npx/342fab060b92676f/node_modules/.bin/wrangler",
    shutil.which("wrangler") or "",
]
TIER_RANK = {"L1-lean": 0, "L2-certified": 1, "L3-reduction": 2, "open": 3}
STATUS_RANK = {"verified": 0, "disproved": 1, "partial": 2, "open": 3}


def find_wrangler() -> str:
    for c in WRANGLER_CANDIDATES:
        if c and Path(c).exists():
            return c
    npx_dir = Path.home() / ".npm" / "_npx"
    if npx_dir.is_dir():
        matches = sorted(
            npx_dir.glob("*/node_modules/.bin/wrangler"),
            key=lambda p: p.stat().st_mtime,
            reverse=True,
        )
        if matches:
            return str(matches[0])
    raise RuntimeError("wrangler CLI not found")


def sql_str(val: str | None) -> str:
    if val is None:
        return "NULL"
    return "'" + str(val).replace("\x00", "").replace("'", "''") + "'"


def read_optional(rel_path: str | None) -> str | None:
    if not rel_path:
        return None
    fp = ROOT / rel_path
    if fp.exists():
        return fp.read_text(encoding="utf-8")
    return None


def trunc(text: str, limit: int) -> str:
    text = (text or "").strip()
    if len(text) <= limit:
        return text
    return text[: limit - 1].rsplit(" ", 1)[0] + "…"


def load_local_records() -> list[dict]:
    by_id: dict[str, dict] = {}
    harvested_dir = ROOT / "catalog" / "harvested"
    if harvested_dir.exists():
        for fp in sorted(harvested_dir.glob("*.jsonl")):
            for line in fp.read_text(encoding="utf-8").splitlines():
                line = line.strip()
                if not line:
                    continue
                rec = json.loads(line)
                by_id[rec["id"]] = rec
    for fp in sorted((ROOT / "problems").glob("*.json")):
        rec = json.loads(fp.read_text(encoding="utf-8"))
        by_id[rec["id"]] = rec
    return list(by_id.values())


def run_d1_file(wrangler: str, db_name: str, sql_path: Path, remote: bool = True) -> None:
    cmd = [wrangler, "d1", "execute", db_name]
    if remote:
        cmd.append("--remote")
    cmd.extend(["--yes", f"--file={sql_path}"])
    res = subprocess.run(cmd, cwd=str(ROOT), capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(f"wrangler d1 execute failed on {sql_path.name}:\n{res.stdout}\n{res.stderr}")


def run_d1_json(wrangler: str, db_name: str, sql: str, remote: bool = True, retries: int = 4) -> list[dict]:
    cmd = [wrangler, "d1", "execute", db_name]
    if remote:
        cmd.append("--remote")
    cmd.extend(["--yes", "--json", "--command", sql])
    for attempt in range(retries):
        res = subprocess.run(cmd, cwd=str(ROOT), capture_output=True, text=True)
        if res.returncode == 0:
            payload = json.loads(res.stdout)
            if isinstance(payload, list) and payload and "results" in payload[0]:
                return payload[0]["results"]
            return []
        if "7429" in (res.stdout + res.stderr) and attempt + 1 < retries:
            time.sleep(6 * (attempt + 1))
            continue
        raise RuntimeError(f"wrangler d1 query failed:\n{res.stdout}\n{res.stderr}")
    return []


def chunk_utf8_text(s: str, max_sql_bytes: int = 55000) -> list[str]:
    """Split text into chunks whose SQL-escaped UTF-8 representation stays well under D1's 100KB statement limit."""
    chunks: list[str] = []
    cur: list[str] = []
    cur_bytes = 2  # enclosing single quotes
    for ch in s:
        b = 2 if ch == "'" else len(ch.encode("utf-8"))
        if cur and cur_bytes + b > max_sql_bytes:
            chunks.append("".join(cur))
            cur = [ch]
            cur_bytes = 2 + b
        else:
            cur.append(ch)
            cur_bytes += b
    if cur or not chunks:
        chunks.append("".join(cur))
    return chunks


def build_problem_sql_rows(records: list[dict], disc_ko_map: dict[str, str]) -> tuple[list[str], list[str]]:
    prob_stmts: list[str] = []
    cross_stmts: list[str] = []

    for rec in records:
        arts = rec.get("artifacts") or {}
        embedded = {
            "lean_statement_code": read_optional(arts.get("lean_statement")),
            "lean_proof_codes": [
                {"path": p, "code": read_optional(p)}
                for p in (arts.get("lean_proofs") or [])
                if read_optional(p) is not None
            ],
            "certificate_code": read_optional(arts.get("certificate_script")),
            "certificate_payload": (
                json.loads(read_optional(arts.get("certificate_json")))
                if read_optional(arts.get("certificate_json"))
                else None
            ),
        }
        detail_json = json.dumps({**rec, "embedded_artifacts": embedded}, separators=(",", ":"), ensure_ascii=False)
        src = rec["source"]
        nodes = rec.get("reduction_tree") or []
        cross = rec.get("cross_disciplines") or []
        prov_kind = (rec.get("provenance") or {}).get("kind", "original")
        tier = rec["verification_tier"]
        status = rec["status"]
        disc = rec["discipline"]

        # Store clean concise snippets in indexed columns, full text in detail_json
        is_seed = tier == "open" and prov_kind == "seed_open" and len(nodes) <= 1
        disc_ko = disc_ko_map.get(disc, disc)
        raw_tko = rec.get("title_ko") or ""
        tko = "" if (is_seed and raw_tko == f"[{disc_ko}] {rec['title']}") else raw_tko

        detail_chunks = chunk_utf8_text(detail_json, max_sql_bytes=55000)
        stmt = (
            "INSERT OR REPLACE INTO problems ("
            "id,title,title_ko,discipline,cross_disciplines,status,verification_tier,"
            "provenance_kind,difficulty,year,doi,arxiv,url,target_ref,citation,authors,"
            "biological_context,biological_context_ko,open_question,open_question_ko,"
            "non_vacuity_checked,reduction_statuses,reduction_count,has_lean_proof,"
            "tier_rank,status_rank,detail_json"
            ") VALUES ("
            f"{sql_str(rec['id'])},{sql_str(rec['title'])},{sql_str(tko)},"
            f"{sql_str(disc)},{sql_str(json.dumps(cross, separators=(',', ':')))},"
            f"{sql_str(status)},{sql_str(tier)},{sql_str(prov_kind)},"
            f"{int(rec.get('difficulty', 60))},{int(src.get('year', 2024))},"
            f"{sql_str(src.get('doi'))},{sql_str(src.get('arxiv'))},{sql_str(src.get('url', ''))},"
            f"{sql_str(trunc(src.get('target_ref', ''), 96))},"
            f"{sql_str(trunc(src.get('citation', ''), 240))},"
            f"{sql_str(json.dumps((src.get('authors') or [])[:3], separators=(',', ':'), ensure_ascii=False))},"
            f"{sql_str(trunc(rec.get('biological_context', ''), 220))},"
            f"{sql_str('' if is_seed else trunc(rec.get('biological_context_ko', ''), 220))},"
            f"{sql_str(trunc(rec.get('open_question', ''), 220))},"
            f"{sql_str('' if is_seed else trunc(rec.get('open_question_ko', ''), 220))},"
            f"{1 if (rec.get('non_vacuity') or {}).get('checked') else 0},"
            f"{sql_str(json.dumps([n.get('status', 'open') for n in nodes[:5]], separators=(',', ':')))},"
            f"{len(nodes)},{1 if arts.get('lean_proofs') else 0},"
            f"{TIER_RANK.get(tier, 3)},{STATUS_RANK.get(status, 3)},{sql_str(detail_chunks[0])}"
            ");"
        )
        prob_stmts.append(stmt)
        for extra_chunk in detail_chunks[1:]:
            prob_stmts.append(
                f"UPDATE problems SET detail_json = detail_json || {sql_str(extra_chunk)} WHERE id = {sql_str(rec['id'])};"
            )
        for cd in cross:
            cross_stmts.append(
                f"INSERT OR IGNORE INTO problem_cross_disciplines (discipline, problem_id) VALUES ({sql_str(cd)}, {sql_str(rec['id'])});"
            )

    return prob_stmts, cross_stmts


def refresh_meta_and_fts(wrangler: str, db_name: str, remote: bool = True, rebuild_fts: bool = True) -> dict:
    site_cfg = json.loads((ROOT / "config/site.json").read_text(encoding="utf-8"))
    tax = json.loads((ROOT / "taxonomy/disciplines.json").read_text(encoding="utf-8"))
    built_at = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

    with tempfile.TemporaryDirectory(prefix="bp-d1-meta-") as tmpdir:
        tmp = Path(tmpdir)
        if rebuild_fts:
            fts_sql = tmp / "rebuild_fts.sql"
            fts_sql.write_text(
                "DELETE FROM problems_fts;\n"
                "INSERT INTO problems_fts(id, title, title_ko, biological_context, open_question, citation, doi, arxiv, discipline) "
                "SELECT id, title, title_ko, biological_context, open_question, citation, COALESCE(doi,''), COALESCE(arxiv,''), discipline FROM problems;\n",
                encoding="utf-8",
            )
            print("  Rebuilding D1 FTS5 full-text search index...", flush=True)
            run_d1_file(wrangler, db_name, fts_sql, remote=remote)

        # Query exact live aggregates in a single pass over problems + cross table
        disc_rows = run_d1_json(
            wrangler,
            db_name,
            "SELECT discipline, COUNT(*) AS total, "
            "SUM(CASE WHEN verification_tier='L1-lean' THEN 1 ELSE 0 END) AS l1, "
            "SUM(CASE WHEN verification_tier='L2-certified' THEN 1 ELSE 0 END) AS l2, "
            "SUM(CASE WHEN verification_tier='L3-reduction' THEN 1 ELSE 0 END) AS l3, "
            "SUM(CASE WHEN verification_tier='open' THEN 1 ELSE 0 END) AS open_cnt, "
            "SUM(CASE WHEN status='open' THEN 1 ELSE 0 END) AS st_open, "
            "SUM(CASE WHEN status='partial' THEN 1 ELSE 0 END) AS st_partial, "
            "SUM(CASE WHEN status='verified' THEN 1 ELSE 0 END) AS st_verified, "
            "SUM(CASE WHEN status='disproved' THEN 1 ELSE 0 END) AS st_disproved, "
            "SUM(CASE WHEN provenance_kind='original' THEN 1 ELSE 0 END) AS pr_original, "
            "SUM(CASE WHEN provenance_kind='independent_verification' THEN 1 ELSE 0 END) AS pr_indep, "
            "SUM(CASE WHEN provenance_kind='seed_open' THEN 1 ELSE 0 END) AS pr_seed, "
            "ROUND(AVG(difficulty)) AS avg_diff "
            "FROM problems GROUP BY discipline;",
            remote=remote,
        )
        cross_rows = run_d1_json(
            wrangler,
            db_name,
            "SELECT discipline, COUNT(*) AS cross_cnt FROM problem_cross_disciplines GROUP BY discipline;",
            remote=remote,
        )

        disc_map = {r["discipline"]: r for r in disc_rows}
        cross_map = {r["discipline"]: int(r["cross_cnt"]) for r in cross_rows}
        by_discipline: dict[str, int] = {}
        by_tier = {"L1-lean": 0, "L2-certified": 0, "L3-reduction": 0, "open": 0}
        by_status = {"open": 0, "partial": 0, "verified": 0, "disproved": 0}
        by_provenance = {"original": 0, "independent_verification": 0, "seed_open": 0}
        matrix = []
        total = 0

        for d in tax["disciplines"]:
            did = d["id"]
            row = disc_map.get(did, {})
            cnt = int(row.get("total") or 0)
            l1 = int(row.get("l1") or 0)
            l2 = int(row.get("l2") or 0)
            l3 = int(row.get("l3") or 0)
            op = int(row.get("open_cnt") or 0)
            avg_d = int(row.get("avg_diff") or 0)
            cc = cross_map.get(did, 0)
            total += cnt
            by_discipline[did] = cnt
            by_tier["L1-lean"] += l1
            by_tier["L2-certified"] += l2
            by_tier["L3-reduction"] += l3
            by_tier["open"] += op
            by_status["open"] += int(row.get("st_open") or 0)
            by_status["partial"] += int(row.get("st_partial") or 0)
            by_status["verified"] += int(row.get("st_verified") or 0)
            by_status["disproved"] += int(row.get("st_disproved") or 0)
            by_provenance["original"] += int(row.get("pr_original") or 0)
            by_provenance["independent_verification"] += int(row.get("pr_indep") or 0)
            by_provenance["seed_open"] += int(row.get("pr_seed") or 0)
            matrix.append({
                "id": did,
                "total": cnt,
                "cross_count": cc,
                "l1": l1,
                "l2": l2,
                "l3": l3,
                "open": op,
                "avg_difficulty": avg_d,
            })

        stats_payload = {
            "site": site_cfg,
            "built_at": built_at,
            "disciplines": tax["disciplines"],
            "stats": {
                "total": total,
                "by_discipline": by_discipline,
                "by_status": by_status,
                "by_tier": by_tier,
                "by_provenance": by_provenance,
                "discipline_matrix": matrix,
            },
        }
        meta_sql = tmp / "meta.sql"
        meta_sql.write_text(
            f"INSERT OR REPLACE INTO meta (key, value) VALUES ('stats', {sql_str(json.dumps(stats_payload, separators=(',', ':'), ensure_ascii=False))});\n",
            encoding="utf-8",
        )
        run_d1_file(wrangler, db_name, meta_sql, remote=remote)
        print(
            f"OK: D1 meta refreshed — total={total:,d} (L1={by_tier['L1-lean']}, L2={by_tier['L2-certified']}, "
            f"L3={by_tier['L3-reduction']}, Open={by_tier['open']:,d}).",
            flush=True,
        )
        return stats_payload


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--db", default="bioproblems-db")
    parser.add_argument("--batch-size", type=int, default=1500, help="Rows per D1 bulk SQL import file")
    parser.add_argument("--local", action="store_true", help="Target local Wrangler D1 instead of --remote")
    parser.add_argument("--refresh-only", action="store_true", help="Only rebuild FTS5 and refresh meta stats")
    parser.add_argument("--skip-fts", action="store_true", help="Skip FTS5 rebuild")
    parser.add_argument("--only-ids", default="", help="Comma-separated problem IDs for fast incremental upsert + FTS update")
    args = parser.parse_args()

    wrangler = find_wrangler()
    remote = not args.local
    only_ids = [x.strip() for x in args.only_ids.split(",") if x.strip()]

    if not args.refresh_only:
        tax = json.loads((ROOT / "taxonomy/disciplines.json").read_text(encoding="utf-8"))
        disc_ko_map = {d["id"]: d["ko"] for d in tax["disciplines"]}
        records = load_local_records()
        if only_ids:
            only_set = set(only_ids)
            records = [r for r in records if r["id"] in only_set]
            found = {r["id"] for r in records}
            missing = sorted(only_set - found)
            if missing:
                raise RuntimeError(f"--only-ids missing local records: {missing}")
            print(f"Incremental D1 upsert for {len(records)} promoted record(s).", flush=True)
        else:
            print(f"Loaded {len(records):,d} local curated+harvested records for D1 sync.", flush=True)
        prob_stmts, cross_stmts = build_problem_sql_rows(records, disc_ko_map)

        with tempfile.TemporaryDirectory(prefix="bp-d1-sync-") as tmpdir:
            tmp = Path(tmpdir)
            if only_ids:
                id_list = ", ".join(sql_str(pid) for pid in only_ids)
                inc_lines = [f"DELETE FROM problem_cross_disciplines WHERE problem_id IN ({id_list});"]
                inc_lines.extend(prob_stmts)
                inc_lines.extend(cross_stmts)
                inc_lines.append(f"DELETE FROM problems_fts WHERE id IN ({id_list});")
                inc_lines.append(
                    "INSERT INTO problems_fts(id, title, title_ko, biological_context, open_question, citation, doi, arxiv, discipline) "
                    "SELECT id, title, title_ko, biological_context, open_question, citation, COALESCE(doi,''), COALESCE(arxiv,''), discipline "
                    f"FROM problems WHERE id IN ({id_list});"
                )
                bf = tmp / "incremental_upsert.sql"
                bf.write_text("\n".join(inc_lines) + "\n", encoding="utf-8")
                run_d1_file(wrangler, args.db, bf, remote=remote)
                refresh_meta_and_fts(wrangler, args.db, remote=remote, rebuild_fts=False)
                return 0

            total_batches = (len(prob_stmts) + args.batch_size - 1) // args.batch_size
            for idx in range(total_batches):
                chunk = prob_stmts[idx * args.batch_size : (idx + 1) * args.batch_size]
                bf = tmp / f"problems_{idx+1:03d}.sql"
                bf.write_text("\n".join(chunk) + "\n", encoding="utf-8")
                mb = bf.stat().st_size / 1024 / 1024
                print(f"  [{idx+1:02d}/{total_batches:02d}] Importing {len(chunk):,d} problems ({mb:.2f} MB)...", flush=True)
                run_d1_file(wrangler, args.db, bf, remote=remote)

            if cross_stmts:
                cross_batch = 8000
                c_total = (len(cross_stmts) + cross_batch - 1) // cross_batch
                for idx in range(c_total):
                    chunk = cross_stmts[idx * cross_batch : (idx + 1) * cross_batch]
                    cf = tmp / f"cross_{idx+1:03d}.sql"
                    cf.write_text("\n".join(chunk) + "\n", encoding="utf-8")
                    print(f"  [cross {idx+1:02d}/{c_total:02d}] Importing {len(chunk):,d} cross-links...", flush=True)
                    run_d1_file(wrangler, args.db, cf, remote=remote)

    refresh_meta_and_fts(wrangler, args.db, remote=remote, rebuild_fts=not args.skip_fts)
    return 0


if __name__ == "__main__":
    sys.exit(main())
