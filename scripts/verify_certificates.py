#!/usr/bin/env python3
"""Run all Tier L2 reproducible symbolic/interval certificate scripts and verify output hashes."""
import concurrent.futures
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"


def verify_one(sc: Path) -> tuple[str | None, str | None]:
    r = subprocess.run([sys.executable, str(sc)], cwd=sc.parent, capture_output=True, text=True)
    if r.returncode != 0:
        return (f"FAIL {sc.relative_to(ROOT)}:\n{r.stdout}\n{r.stderr}", None)
    cert_file = sc.parent / "certificate.json"
    if not cert_file.exists():
        return (f"FAIL {sc.relative_to(ROOT)}: did not produce certificate.json", None)
    data = json.loads(cert_file.read_text(encoding="utf-8"))
    if data.get("verified") is not True:
        return (f"FAIL {cert_file.relative_to(ROOT)}: verified != true", None)
    recorded = data.get("sha256", "")
    check_copy = {k: v for k, v in data.items() if k != "sha256"}
    recomputed = hashlib.sha256(json.dumps(check_copy, sort_keys=True, indent=2).encode()).hexdigest()
    if recorded != recomputed:
        return (f"FAIL {cert_file.relative_to(ROOT)}: sha256 mismatch", None)
    ok_line = f"  [CERT OK] {data['problem_id']} ({data.get('tool')}, checks={len(data.get('checks', []))}, sha256={recorded[:12]})"
    return (None, ok_line)


def main() -> int:
    scripts = sorted(CERT_DIR.glob("*/verify.py"))
    if not scripts:
        print("FAIL: no certificate verify.py scripts found")
        return 1

    workers = max(1, int(os.environ.get("BIOPROBLEMS_CERT_JOBS", str(min(8, os.cpu_count() or 4)))))
    if workers == 1:
        results = [verify_one(sc) for sc in scripts]
    else:
        with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
            results = list(ex.map(verify_one, scripts))

    for err, ok_line in results:
        if err:
            print(err)
            return 1
        print(ok_line, flush=True)

    print(f"OK: Verified {len(scripts)} Tier L2 symbolic/numeric certificates.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
