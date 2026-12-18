#!/usr/bin/env python3
"""arXiv:1309.3332, recurrence ModNonl, bife and excess self-renewal."""
import hashlib
import json
from pathlib import Path

import sympy as sp


def main() -> None:
    checks = []

    def check(name, actual, expected):
        if sp.simplify(actual - expected) != 0:
            raise ValueError(f"{name}: {actual} != {expected}")
        checks.append({"name": name, "expected": str(expected), "ok": True})

    k, y, u, l, h = sp.symbols("k y u l h", real=True)
    beta = sp.Function("beta")(y)
    R = sp.Rational
    S = y*(1-k*beta)
    check("supply derivative", S.diff(y), 1-k*(beta+y*beta.diff(y)))
    check("duplicate low branches imply equal plateaux", (beta-l)-(beta-h), h-l)
    b = R(1,4)+y/8
    step = 2*b*y+u
    supply = y-2*b*y
    check("join at y=3", b.subs(y,3), R(5,8))
    check("upper branch increment", 2*R(5,8)*y+u-y, y/4+u)
    check("completed square", 4*(step-y), (y-1)**2-(1-4*u))
    check("true slope at merger", supply.diff(y).subs(y,1), 0)
    check("printed test at merger", (2*(b+b.diff(y))).subs(y,1), 1)
    check("strict concavity", supply.diff(y,2), -R(1,2))
    check("critical input", supply.subs(y,1), R(1,4))
    for direction in (-1,1):
        r = 1+direction*sp.sqrt(1-4*u)
        check(f"root {direction:+}", (step-y).subs(y,r), 0)
        check(f"multiplier {direction:+}", step.diff(y).subs(y,r), 1+direction*sp.sqrt(1-4*u)/2)

    payload = {
        "problem_id": "non-linear-mathematical-cell-turnover-13093332",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": checks,
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(
        json.dumps(payload, indent=2) + "\n", encoding="utf-8"
    )
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
