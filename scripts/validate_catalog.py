#!/usr/bin/env python3
"""Validate all BioProblems catalog records against taxonomy, schema rules, and file links."""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def main() -> int:
    site_cfg = json.loads((ROOT / "config/site.json").read_text(encoding="utf-8"))
    tax = json.loads((ROOT / "taxonomy/disciplines.json").read_text(encoding="utf-8"))
    valid_disciplines = {d["id"] for d in tax["disciplines"]}
    assert len(valid_disciplines) == 12, f"Expected 12 disciplines, found {len(valid_disciplines)}"

    problem_files = sorted((ROOT / "problems").glob("*.json"))
    if not problem_files:
        print("FAIL: no problem JSON files found in problems/")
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

    for fp in problem_files:
        try:
            data = json.loads(fp.read_text(encoding="utf-8"))
        except Exception as exc:
            errors.append(f"{fp.name}: invalid JSON ({exc})")
            continue

        pid = data.get("id", "")
        if pid != fp.stem:
            errors.append(f"{fp.name}: id '{pid}' does not match filename stem '{fp.stem}'")
        if not re.match(r"^[a-z0-9]+(-[a-z0-9]+)*$", pid):
            errors.append(f"{fp.name}: invalid slug id '{pid}'")
        if pid in seen_ids:
            errors.append(f"{fp.name}: duplicate id '{pid}'")
        seen_ids.add(pid)

        for k in required_keys:
            if k not in data:
                errors.append(f"{fp.name}: missing required key '{k}'")

        disc = data.get("discipline")
        if disc not in valid_disciplines:
            errors.append(f"{fp.name}: unknown discipline '{disc}'")
        else:
            covered.add(disc)

        for cd in data.get("cross_disciplines", []):
            if cd not in valid_disciplines:
                errors.append(f"{fp.name}: unknown cross_discipline '{cd}'")
            if cd == disc:
                errors.append(f"{fp.name}: cross_discipline repeats primary discipline '{cd}'")

        if data.get("status") not in valid_status:
            errors.append(f"{fp.name}: invalid status '{data.get('status')}'")
        if data.get("verification_tier") not in valid_tiers:
            errors.append(f"{fp.name}: invalid verification_tier '{data.get('verification_tier')}'")

        src = data.get("source", {})
        url = src.get("url", "")
        if not isinstance(url, str) or not url.startswith("https://"):
            errors.append(f"{fp.name}: source.url must start with https://")

        # Verify referenced local artifact paths exist
        arts = data.get("artifacts", {})
        for field in ("lean_statement", "certificate_script", "certificate_json"):
            val = arts.get(field)
            if val and not (ROOT / val).exists():
                # certificate_json may be generated on verify_certificates run; warn only if script missing
                if field != "certificate_json":
                    errors.append(f"{fp.name}: missing artifact {field} -> {val}")
        for field in ("lean_reductions", "lean_proofs"):
            for val in arts.get(field, []) or []:
                if not (ROOT / val).exists():
                    errors.append(f"{fp.name}: missing artifact {field} -> {val}")

        # Enforce tier-to-artifact honesty so no badge is claimed without in-repo machine verification
        tier = data.get("verification_tier")
        if tier == "L1-lean":
            if not arts.get("lean_statement") or not (arts.get("lean_proofs") or []):
                errors.append(f"{fp.name}: verification_tier 'L1-lean' requires non-empty artifacts.lean_statement and artifacts.lean_proofs")
        elif tier == "L2-certified":
            if not arts.get("certificate_script"):
                errors.append(f"{fp.name}: verification_tier 'L2-certified' requires non-empty artifacts.certificate_script")

        # Verify reduction tree parent integrity
        nodes = data.get("reduction_tree", [])
        node_ids = {n.get("id") for n in nodes}
        for n in nodes:
            par = n.get("parent")
            if par is not None and par not in node_ids:
                errors.append(f"{fp.name}: reduction node '{n.get('id')}' references missing parent '{par}'")

        # Optional provenance validation (distinguishes original first-solves from clean-room re-verifications & open seeds)
        prov = data.get("provenance")
        if prov is not None:
            valid_prov = {"original", "independent_verification", "seed_open"}
            if not isinstance(prov, dict) or prov.get("kind") not in valid_prov:
                errors.append(f"{fp.name}: invalid provenance.kind '{prov}'")
            up_url = prov.get("upstream_url") if isinstance(prov, dict) else None
            if up_url is not None and (not isinstance(up_url, str) or not up_url.startswith("https://")):
                errors.append(f"{fp.name}: provenance.upstream_url must start with https://")

    missing_disciplines = sorted(valid_disciplines - covered)
    if missing_disciplines:
        print(f"WARN: disciplines without problems yet: {missing_disciplines}")

    if errors:
        print(f"FAIL: {len(errors)} catalog validation error(s):")
        for e in errors:
            print("  -", e)
        return 1

    print(
        f"OK: {site_cfg['name']} ({site_cfg['domain']}) validated {len(problem_files)} problems "
        f"across {len(covered)}/12 flat disciplines (0 errors)."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
