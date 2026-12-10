#!/usr/bin/env python3
"""Compile problems/*.json + catalog/harvested/*.jsonl into lean catalog index, 256 detail shards & public API."""
import json
import shutil
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SITE_PUBLIC = ROOT / "site" / "public"
DATA_DIR = SITE_PUBLIC / "data"
SHARDS_DIR = DATA_DIR / "shards"
LEGACY_PROB_DIR = DATA_DIR / "problems"
API_DIR = SITE_PUBLIC / "api"


def fnv1a_shard(problem_id: str) -> str:
    """Deterministic 2-hex-char shard ('00'..'ff') using 32-bit FNV-1a over UTF-8 bytes."""
    h = 0x811C9DC5
    for b in problem_id.encode("utf-8"):
        h ^= b
        h = (h * 0x01000193) & 0xFFFFFFFF
    return f"{h & 0xFF:02x}"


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


def load_all_problems() -> list[dict]:
    """Load curated problems/*.json (priority) + catalog/harvested/*.jsonl."""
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

    # Curated / promoted records in problems/*.json always take precedence
    for fp in sorted((ROOT / "problems").glob("*.json")):
        rec = json.loads(fp.read_text(encoding="utf-8"))
        by_id[rec["id"]] = rec

    return list(by_id.values())


def to_index_record(rec: dict, disc_ko_map: dict[str, str]) -> dict:
    """Build a compact index record for catalog.json so 10,000–15,000+ problems load fast."""
    is_harvested_seed = (
        rec.get("verification_tier") == "open"
        and (rec.get("provenance") or {}).get("kind") == "seed_open"
        and len(rec.get("reduction_tree") or []) <= 1
    )
    src = rec["source"]
    disc_ko = disc_ko_map.get(rec["discipline"], rec["discipline"])
    raw_tko = rec.get("title_ko") or ""
    # Omit redundant Korean title prefix '[분과] <exact English title>' in index; frontend derives it cleanly
    compact_tko = "" if (is_harvested_seed and raw_tko == f"[{disc_ko}] {rec['title']}") else raw_tko

    bio_en = trunc(rec.get("biological_context", ""), 135 if is_harvested_seed else 320)
    bio_ko_raw = rec.get("biological_context_ko", "")
    compact_bio_ko = "" if is_harvested_seed else trunc(bio_ko_raw, 320)
    open_en = "" if is_harvested_seed else trunc(rec.get("open_question", ""), 280)
    open_ko = "" if is_harvested_seed else trunc(rec.get("open_question_ko", ""), 280)

    arts = rec.get("artifacts") or {}
    nodes = rec.get("reduction_tree") or []

    return {
        "id": rec["id"],
        "title": rec["title"],
        "title_ko": compact_tko,
        "discipline": rec["discipline"],
        "cross_disciplines": rec.get("cross_disciplines") or [],
        "status": rec["status"],
        "verification_tier": rec["verification_tier"],
        "difficulty": rec["difficulty"],
        "source": {
            "citation": "" if is_harvested_seed else src.get("citation", ""),
            "authors": (src.get("authors") or [])[:1 if is_harvested_seed else 2],
            "year": src.get("year", 2024),
            "doi": src.get("doi"),
            "arxiv": src.get("arxiv"),
            "url": src.get("url", ""),
            "target_ref": "" if is_harvested_seed else trunc(src.get("target_ref", ""), 64),
        },
        "biological_context": bio_en,
        "biological_context_ko": compact_bio_ko,
        "open_question": open_en,
        "open_question_ko": open_ko,
        "non_vacuity": {
            "checked": bool((rec.get("non_vacuity") or {}).get("checked", False)),
        },
        "provenance": {
            "kind": (rec.get("provenance") or {}).get("kind", "original"),
        },
        "reduction_statuses": [n.get("status", "open") for n in nodes[:5]],
        "reduction_count": len(nodes),
        "has_lean_proof": bool(arts.get("lean_proofs")),
    }


def main() -> None:
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    SHARDS_DIR.mkdir(parents=True, exist_ok=True)
    API_DIR.mkdir(parents=True, exist_ok=True)

    # Remove legacy per-problem directory so static bundle stays ~275 files (well below Cloudflare 20k cap)
    if LEGACY_PROB_DIR.exists():
        shutil.rmtree(LEGACY_PROB_DIR)
    for stale in SHARDS_DIR.glob("*.json"):
        stale.unlink()

    site_cfg = json.loads((ROOT / "config/site.json").read_text(encoding="utf-8"))
    tax = json.loads((ROOT / "taxonomy/disciplines.json").read_text(encoding="utf-8"))
    disc_ko_map = {d["id"]: d["ko"] for d in tax["disciplines"]}
    built_at = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

    all_records = load_all_problems()
    counts_by_discipline = {d["id"]: 0 for d in tax["disciplines"]}
    counts_by_status = {"open": 0, "partial": 0, "verified": 0, "disproved": 0}
    counts_by_tier = {"open": 0, "L3-reduction": 0, "L2-certified": 0, "L1-lean": 0}

    shards: dict[str, dict[str, dict]] = {f"{i:02x}": {} for i in range(256)}
    index_records: list[dict] = []
    api_items: list[dict] = []

    # Sort deterministically: L1-lean first, then verified/partial/disproved/open, then difficulty desc
    order_tier = {"L1-lean": 0, "L2-certified": 1, "L3-reduction": 2, "open": 3}
    order_status = {"verified": 0, "disproved": 1, "partial": 2, "open": 3}
    all_records.sort(
        key=lambda r: (
            order_tier.get(r["verification_tier"], 9),
            order_status.get(r["status"], 9),
            -r.get("difficulty", 0),
            -(r.get("source") or {}).get("year", 0),
            r["id"],
        )
    )

    for rec in all_records:
        counts_by_discipline[rec["discipline"]] = counts_by_discipline.get(rec["discipline"], 0) + 1
        counts_by_status[rec["status"]] = counts_by_status.get(rec["status"], 0) + 1
        counts_by_tier[rec["verification_tier"]] = counts_by_tier.get(rec["verification_tier"], 0) + 1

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

        detail_record = {**rec, "embedded_artifacts": embedded}
        shard_hex = fnv1a_shard(rec["id"])
        shards[shard_hex][rec["id"]] = detail_record
        index_records.append(to_index_record(rec, disc_ko_map))
        api_items.append(
            {
                "id": rec["id"],
                "title": rec["title"],
                "discipline": rec["discipline"],
                "status": rec["status"],
                "verification_tier": rec["verification_tier"],
                "provenance_kind": (rec.get("provenance") or {}).get("kind", "original"),
                "difficulty": rec["difficulty"],
                "source_url": rec["source"]["url"],
                "detail_shard": f"/data/shards/{shard_hex}.json",
                "detail_json": f"/data/problems/{rec['id']}.json",
            }
        )

    for shard_hex, payload in shards.items():
        (SHARDS_DIR / f"{shard_hex}.json").write_text(
            json.dumps(payload, separators=(",", ":"), ensure_ascii=False) + "\n",
            encoding="utf-8",
        )

    catalog = {
        "site": site_cfg,
        "built_at": built_at,
        "disciplines": tax["disciplines"],
        "stats": {
            "total": len(index_records),
            "by_discipline": counts_by_discipline,
            "by_status": counts_by_status,
            "by_tier": counts_by_tier,
        },
        "problems": index_records,
    }

    (DATA_DIR / "catalog.json").write_text(
        json.dumps(catalog, separators=(",", ":"), ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    (API_DIR / "problems.json").write_text(
        json.dumps(
            {
                "platform": site_cfg["name"],
                "domain": site_cfg["domain"],
                "built_at": built_at,
                "total": len(api_items),
                "disciplines": [d["id"] for d in tax["disciplines"]],
                "items": api_items,
            },
            separators=(",", ":"),
            ensure_ascii=False,
        )
        + "\n",
        encoding="utf-8",
    )

    join_txt = f"""# {site_cfg['name']} ({site_cfg['domain']}) — Open Biomedical Problems Contributor Protocol

Welcome to {site_cfg['name']} ({site_cfg['url']}), an open research workbench for hard biomedical and clinical problems.

## 1. Machine-Readable Endpoints
- Catalog JSON API: {site_cfg['url']}/api/problems.json
- Workbench Index Data: {site_cfg['url']}/data/catalog.json
- Per-Problem Full Detail & Artifacts: {site_cfg['url']}/data/problems/<problem-id>.json
- Sharded Detail Bundles (256 FNV-1a shards): {site_cfg['url']}/data/shards/<00..ff>.json
- Source Repository: {site_cfg['repoUrl']}

## 2. Twelve Equal Flat Biomedical Disciplines
{", ".join(d["id"] for d in tax["disciplines"])}

## 3. Verification Tiers
- L1-lean: Machine-checked Lean 4.33.1 + Mathlib proof, 0 sorry, standard axioms {{propext, Classical.choice, Quot.sound}}, plus mandatory `theorem nonvacuous` witness in `lean/BioProblems/Statements/`.
- L2-certified: Deterministic SymPy / FLINT / interval-arithmetic verification script (`certificates/<id>/verify.py`) producing SHA-256 verified `certificate.json`.
- L3-reduction: Explicit reduction tree splitting an open problem into verified lemmas and concrete open bottlenecks.
- open: Paper-anchored unsolved conjecture with verified DOI/PMID/arXiv reference and clear biological motivation.

## 4. How to Contribute (Human Researchers & AI Agents)
1. Fork {site_cfg['repoUrl']}.
2. To propose or promote a problem: add `problems/<slug>.json` referencing a real published paper or preprint (DOI/PMID/arXiv/MathOverflow).
3. To submit an L1 Lean formalization/proof: add `lean/BioProblems/Statements/<Name>.lean` (with `theorem nonvacuous`) and `lean/BioProblems/Proofs/<Name>.lean` (0 sorry).
4. To submit an L2 symbolic/interval certificate: add `certificates/<id>/verify.py` and run `python3 scripts/verify_certificates.py`.
5. Run locally:
   python3 scripts/validate_catalog.py
   python3 scripts/verify_certificates.py
   python3 scripts/verify_lean.py
6. Open a Pull Request. CI verifies schema, certificates, Lean compilation, non-vacuity, and axiom audit automatically.
"""
    (SITE_PUBLIC / "join.txt").write_text(join_txt, encoding="utf-8")

    llms_txt = (
        f"# {site_cfg['name']}\n"
        f"> {site_cfg['description']['en']}\n\n"
        f"## Core Links\n"
        f"- [Catalog API]({site_cfg['url']}/api/problems.json)\n"
        f"- [Contributor & Agent Protocol]({site_cfg['url']}/join.txt)\n"
        f"- [GitHub Repository]({site_cfg['repoUrl']})\n\n"
        f"## Disciplines (12 equal flat biomedical disciplines)\n"
        + "\n".join(
            f"- {d['en']} (`{d['id']}`): {d['summary_en']} ({counts_by_discipline.get(d['id'], 0):,d} problems)"
            for d in tax["disciplines"]
        )
        + "\n"
    )
    (SITE_PUBLIC / "llms.txt").write_text(llms_txt, encoding="utf-8")

    # Sitemap (up to 50,000 URLs per XML sitemap standard)
    urls = [
        f"{site_cfg['url']}/",
        f"{site_cfg['url']}/atlas",
        f"{site_cfg['url']}/protocol",
        f"{site_cfg['url']}/propose",
        f"{site_cfg['url']}/contribute",
    ] + [f"{site_cfg['url']}/p/{p['id']}" for p in index_records[:45000]]
    sitemap_xml = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        + "".join(f"  <url><loc>{u}</loc><lastmod>{built_at[:10]}</lastmod></url>\n" for u in urls)
        + "</urlset>\n"
    )
    (SITE_PUBLIC / "sitemap.xml").write_text(sitemap_xml, encoding="utf-8")
    (SITE_PUBLIC / "robots.txt").write_text(
        f"User-agent: *\nAllow: /\nSitemap: {site_cfg['url']}/sitemap.xml\n",
        encoding="utf-8",
    )

    cat_kb = (DATA_DIR / "catalog.json").stat().st_size / 1024
    print(
        f"OK: Built site data for {len(index_records):,d} problems across 256 shards "
        f"(catalog.json={cat_kb:,.1f} KB, L1={counts_by_tier['L1-lean']}, L2={counts_by_tier['L2-certified']}, "
        f"L3={counts_by_tier['L3-reduction']}, Open={counts_by_tier['open']:,d})."
    )


if __name__ == "__main__":
    main()
