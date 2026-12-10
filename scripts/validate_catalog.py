#!/usr/bin/env python3
"""Validate all BioProblems catalog records (curated problems/*.json + catalog/harvested/*.jsonl)."""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def iter_all_records() -> list[tuple[str, dict, str | None]]:
    """Return (source_label, record, expected_stem_or_none) for all curated + harvested records."""
    items: list[tuple[str, dict, str | None]] = []

    for fp in sorted((ROOT / "problems").glob("*.json")):
        data = json.loads(fp.read_text(encoding="utf-8"))
        items.append((f"problems/{fp.name}", data, fp.stem))

    harvested_dir = ROOT / "catalog" / "harvested"
    if harvested_dir.exists():
        for fp in sorted(harvested_dir.glob("*.jsonl")):
            for lineno, line in enumerate(fp.read_text(encoding="utf-8").splitlines(), 1):
                line = line.strip()
                if not line:
                    continue
                data = json.loads(line)
                items.append((f"catalog/harvested/{fp.name}:{lineno}", data, None))

    return items


def main() -> int:
    site_cfg = json.loads((ROOT / "config/site.json").read_text(encoding="utf-8"))
    tax = json.loads((ROOT / "taxonomy/disciplines.json").read_text(encoding="utf-8"))
    valid_disciplines = {d["id"] for d in tax["disciplines"]}
    assert len(valid_disciplines) == 12, f"Expected 12 disciplines, found {len(valid_disciplines)}"

    try:
        records = iter_all_records()
    except Exception as exc:
        print(f"FAIL: JSON parse error while loading catalog ({exc})")
        return 1

    if not records:
        print("FAIL: no problem records found in problems/ or catalog/harvested/")
        return 1

    errors = []
    seen_ids = set()
    covered = set()

    required_keys = [
        "id", "title", "title_ko", "discipline", "status", "verification_tier",
        "source", "biological_context", "biological_context_ko", "mathematical_statement",
        "open_question", "open_question_ko", "difficulty", "non_vacuity",
        "artifacts", "reduction_tree", "contributors", "created_at", "updated_at",
    ]
    valid_status = {"open", "partial", "verified", "disproved"}
    valid_tiers = {"open", "L3-reduction", "L2-certified", "L1-lean"}
    slug_re = re.compile(r"^[a-z0-9]+(-[a-z0-9]+)*$")

    for label, data, expected_stem in records:
        pid = data.get("id", "")
        if expected_stem is not None and pid != expected_stem:
            errors.append(f"{label}: id '{pid}' does not match filename stem '{expected_stem}'")
        if not slug_re.match(pid):
            errors.append(f"{label}: invalid slug id '{pid}'")
        if pid in seen_ids:
            errors.append(f"{label}: duplicate id '{pid}'")
        seen_ids.add(pid)

        for k in required_keys:
            if k not in data:
                errors.append(f"{label}: missing required key '{k}'")

        disc = data.get("discipline")
        if disc not in valid_disciplines:
            errors.append(f"{label}: unknown discipline '{disc}'")
        else:
            covered.add(disc)

        for cd in data.get("cross_disciplines", []):
            if cd not in valid_disciplines:
                errors.append(f"{label}: unknown cross_discipline '{cd}'")
            if cd == disc:
                errors.append(f"{label}: cross_discipline repeats primary discipline '{cd}'")

        if data.get("status") not in valid_status:
            errors.append(f"{label}: invalid status '{data.get('status')}'")
        if data.get("verification_tier") not in valid_tiers:
            errors.append(f"{label}: invalid verification_tier '{data.get('verification_tier')}'")

        src = data.get("source", {})
        url = src.get("url", "")
        if not isinstance(url, str) or not url.startswith("https://"):
            errors.append(f"{label}: source.url must start with https://")

        arts = data.get("artifacts", {})
        for field in ("lean_statement", "certificate_script", "certificate_json"):
            val = arts.get(field)
            if val and not (ROOT / val).exists():
                if field != "certificate_json":
                    errors.append(f"{label}: missing artifact {field} -> {val}")
        for field in ("lean_reductions", "lean_proofs"):
            for val in arts.get(field, []) or []:
                if not (ROOT / val).exists():
                    errors.append(f"{label}: missing artifact {field} -> {val}")

        tier = data.get("verification_tier")
        if tier == "L1-lean":
            if not arts.get("lean_statement") or not (arts.get("lean_proofs") or []):
                errors.append(f"{label}: verification_tier 'L1-lean' requires non-empty artifacts.lean_statement and artifacts.lean_proofs")
        elif tier == "L2-certified":
            if not arts.get("certificate_script"):
                errors.append(f"{label}: verification_tier 'L2-certified' requires non-empty artifacts.certificate_script")

        nodes = data.get("reduction_tree", [])
        node_ids = {n.get("id") for n in nodes}
        for n in nodes:
            par = n.get("parent")
            if par is not None and par not in node_ids:
                errors.append(f"{label}: reduction node '{n.get('id')}' references missing parent '{par}'")

        prov = data.get("provenance")
        if prov is not None:
            valid_prov = {"original", "independent_verification", "seed_open"}
            if not isinstance(prov, dict) or prov.get("kind") not in valid_prov:
                errors.append(f"{label}: invalid provenance.kind '{prov}'")
            up_url = prov.get("upstream_url") if isinstance(prov, dict) else None
            if up_url is not None and (not isinstance(up_url, str) or not up_url.startswith("https://")):
                errors.append(f"{label}: provenance.upstream_url must start with https://")

        if len(errors) >= 50:
            break

    missing_disciplines = sorted(valid_disciplines - covered)
    if missing_disciplines:
        print(f"WARN: disciplines without problems yet: {missing_disciplines}")

    if errors:
        print(f"FAIL: {len(errors)} catalog validation error(s):")
        for e in errors:
            print("  -", e)
        return 1

    curated_count = sum(1 for _, _, stem in records if stem is not None)
    harvested_count = len(records) - curated_count
    print(
        f"OK: {site_cfg['name']} ({site_cfg['domain']}) validated {len(records):,d} problems "
        f"(curated={curated_count}, harvested={harvested_count:,d}) across {len(covered)}/12 flat disciplines (0 errors)."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
