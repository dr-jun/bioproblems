#!/usr/bin/env python3
"""Run all Tier L2 reproducible symbolic/interval certificate scripts and verify output hashes."""
import hashlib
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"


def main() -> int:
    scripts = sorted(CERT_DIR.glob("*/verify.py"))
    if not scripts:
        print("FAIL: no certificate verify.py scripts found")
        return 1

    for sc in scripts:
        r = subprocess.run([sys.executable, str(sc)], cwd=sc.parent, capture_output=True, text=True)
        if r.returncode != 0:
            print(f"FAIL {sc.relative_to(ROOT)}:\n{r.stdout}\n{r.stderr}")
            return 1
        cert_file = sc.parent / "certificate.json"
        if not cert_file.exists():
            print(f"FAIL {sc.relative_to(ROOT)}: did not produce certificate.json")
            return 1
        data = json.loads(cert_file.read_text(encoding="utf-8"))
        if data.get("verified") is not True:
            print(f"FAIL {cert_file.relative_to(ROOT)}: verified != true")
            return 1
        recorded = data.get("sha256", "")
        check_copy = {k: v for k, v in data.items() if k != "sha256"}
        recomputed = hashlib.sha256(json.dumps(check_copy, sort_keys=True, indent=2).encode()).hexdigest()
        if recorded != recomputed:
            print(f"FAIL {cert_file.relative_to(ROOT)}: sha256 mismatch")
            return 1
        print(f"  [CERT OK] {data['problem_id']} ({data.get('tool')}, checks={len(data.get('checks', []))}, sha256={recorded[:12]})")

    print(f"OK: Verified {len(scripts)} Tier L2 symbolic/numeric certificates.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
