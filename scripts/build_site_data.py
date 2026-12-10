#!/usr/bin/env python3
"""Compile problems/, taxonomy/, config/, Lean files, and L2 certificates into static site data & public API."""
import json
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SITE_PUBLIC = ROOT / "site" / "public"
DATA_DIR = SITE_PUBLIC / "data"
PROB_DATA_DIR = DATA_DIR / "problems"
API_DIR = SITE_PUBLIC / "api"


def read_optional(rel_path: str | None) -> str | None:
    if not rel_path:
        return None
    fp = ROOT / rel_path
    if fp.exists():
        return fp.read_text(encoding="utf-8")
    return None


def main() -> None:
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    PROB_DATA_DIR.mkdir(parents=True, exist_ok=True)
    API_DIR.mkdir(parents=True, exist_ok=True)

    site_cfg = json.loads((ROOT / "config/site.json").read_text(encoding="utf-8"))
    tax = json.loads((ROOT / "taxonomy/disciplines.json").read_text(encoding="utf-8"))
    built_at = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

    problems_summary = []
    counts_by_discipline = {d["id"]: 0 for d in tax["disciplines"]}
    counts_by_status = {"open": 0, "partial": 0, "verified": 0, "disproved": 0}
    counts_by_tier = {"open": 0, "L3-reduction": 0, "L2-certified": 0, "L1-lean": 0}

    for fp in sorted((ROOT / "problems").glob("*.json")):
        rec = json.loads(fp.read_text(encoding="utf-8"))
        counts_by_discipline[rec["discipline"]] = counts_by_discipline.get(rec["discipline"], 0) + 1
        counts_by_status[rec["status"]] = counts_by_status.get(rec["status"], 0) + 1
        counts_by_tier[rec["verification_tier"]] = counts_by_tier.get(rec["verification_tier"], 0) + 1

        # Embed source files for the web workbench inspector
        arts = rec.get("artifacts", {})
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
        (PROB_DATA_DIR / f"{rec['id']}.json").write_text(
            json.dumps(detail_record, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
        )
        problems_summary.append(rec)

    # Sort deterministically: L1-lean / verified / partial / open, then difficulty desc
    order_status = {"verified": 0, "partial": 1, "open": 2, "disproved": 3}
    problems_summary.sort(key=lambda r: (order_status.get(r["status"], 9), -r.get("difficulty", 0), r["id"]))

    catalog = {
        "site": site_cfg,
        "built_at": built_at,
        "disciplines": tax["disciplines"],
        "stats": {
            "total": len(problems_summary),
            "by_discipline": counts_by_discipline,
            "by_status": counts_by_status,
            "by_tier": counts_by_tier,
        },
        "problems": problems_summary,
    }

    (DATA_DIR / "catalog.json").write_text(
        json.dumps(catalog, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    (API_DIR / "problems.json").write_text(
        json.dumps(
            {
                "platform": site_cfg["name"],
                "domain": site_cfg["domain"],
                "built_at": built_at,
                "total": len(problems_summary),
                "disciplines": [d["id"] for d in tax["disciplines"]],
                "items": [
                    {
                        "id": p["id"],
                        "title": p["title"],
                        "discipline": p["discipline"],
                        "status": p["status"],
                        "verification_tier": p["verification_tier"],
                        "provenance_kind": p.get("provenance", {}).get("kind", "original"),
                        "difficulty": p["difficulty"],
                        "source_url": p["source"]["url"],
                        "detail_json": f"/data/problems/{p['id']}.json",
                    }
                    for p in problems_summary
                ],
            },
            indent=2,
            ensure_ascii=False,
        )
        + "\n",
        encoding="utf-8",
    )

    # Generate agent-readable join.txt and llms.txt
    join_txt = f"""# {site_cfg['name']} ({site_cfg['domain']}) — Open Biomedical Problems Contributor Protocol

Welcome to {site_cfg['name']} ({site_cfg['url']}), an open research workbench for hard biomedical and clinical problems.

## 1. Machine-Readable Endpoints
- Catalog JSON API: {site_cfg['url']}/api/problems.json
- Full Workbench Data: {site_cfg['url']}/data/catalog.json
- Per-Problem Detail & Artifacts: {site_cfg['url']}/data/problems/<problem-id>.json
- Source Repository: {site_cfg['repoUrl']}

## 2. Twelve Equal Flat Biomedical Disciplines
{", ".join(d["id"] for d in tax["disciplines"])}

## 3. Verification Tiers
- L1-lean: Machine-checked Lean 4.33.1 + Mathlib proof, 0 sorry, standard axioms {{propext, Classical.choice, Quot.sound}}, plus mandatory `theorem nonvacuous` witness in `lean/BioProblems/Statements/`.
- L2-certified: Deterministic SymPy / FLINT / interval-arithmetic verification script (`certificates/<id>/verify.py`) producing SHA-256 verified `certificate.json`.
- L3-reduction: Explicit reduction tree splitting an open problem into verified lemmas and concrete open bottlenecks.
- open: Paper-anchored unsolved conjecture with verified DOI/arXiv reference and clear biological motivation.

## 4. How to Contribute (Human Researchers & AI Agents)
1. Fork {site_cfg['repoUrl']}.
2. To propose a new problem: add `problems/<slug>.json` referencing a real published paper or preprint (DOI/arXiv/MathOverflow).
3. To submit an L1 Lean formalization/proof: add `lean/BioProblems/Statements/<Name>.lean` (with `theorem nonvacuous`) and `lean/BioProblems/Proofs/<Name>.lean` (0 sorry).
4. To submit an L2 symbolic/interval certificate: add `certificates/<id>/verify.py` and run `python3 scripts/verify_certificates.py`.
5. Run locally:
   python3 scripts/validate_catalog.py
   python3 scripts/verify_certificates.py
   python3 scripts/verify_lean.py
6. Open a Pull Request. CI verifies schema, certificates, Lean compilation, non-vacuity, and axiom audit automatically.
"""
    (SITE_PUBLIC / "join.txt").write_text(join_txt, encoding="utf-8")

    llms_txt = f"""# {site_cfg['name']}
> {site_cfg['description']['en']}

## Core Links
- [Catalog API]({site_cfg['url']}/api/problems.json)
- [Contributor & Agent Protocol]({site_cfg['url']}/join.txt)
- [GitHub Repository]({site_cfg['repoUrl']})

## Disciplines (12 equal flat biomedical disciplines)
""" + "\n".join(f"- {d['en']} (`{d['id']}`): {d['summary_en']}" for d in tax["disciplines"]) + "\n"
    (SITE_PUBLIC / "llms.txt").write_text(llms_txt, encoding="utf-8")

    # Generate sitemap.xml and robots.txt for search / academic crawlers
    urls = [
        f"{site_cfg['url']}/",
        f"{site_cfg['url']}/atlas",
        f"{site_cfg['url']}/protocol",
        f"{site_cfg['url']}/propose",
        f"{site_cfg['url']}/contribute",
    ] + [f"{site_cfg['url']}/p/{p['id']}" for p in problems_summary]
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

    print(
        f"OK: Built site data for {len(problems_summary)} problems "
        f"(L1={counts_by_tier['L1-lean']}, L2={counts_by_tier['L2-certified']}, "
        f"L3={counts_by_tier['L3-reduction']}, Open={counts_by_tier['open']})."
    )


if __name__ == "__main__":
    main()
