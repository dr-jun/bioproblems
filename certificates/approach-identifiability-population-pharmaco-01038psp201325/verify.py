#!/usr/bin/env python3
"""Exact symbolic checks for PMC3697038.1, Eqs. (2)–(5), fixed effects."""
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

    a, b, t, r, s, u, v = sp.symbols("a b t r s u v", positive=True)
    g = (t-1)*(t-2)*(t-3)
    f = a + b*g  # constructed fixed-effects response
    J = sp.Matrix([f.subs(t, ti) for ti in (r, s, u)]).jacobian([a, b])
    F = J.T * (v*sp.eye(3)).inv() * J
    det = F.det()
    spread = sum((g.subs(t, i)-g.subs(t, j))**2 for i, j in [(r, s), (r, u), (s, u)])
    check("Gram sum of squares", det*v**2, spread)
    check("curve value at 1", f.subs(t, 1), a)
    check("curve value at 4", f.subs(t, 4), a+6*b)
    bad = det.subs({r: 1, s: 2, u: 3})
    good = det.subs({r: 1, s: 2, u: 4})
    check("singular for every variance", bad, 0)
    check("distinct full rank design", good, 72/v**2)
    check("right limit on singular design", sp.limit(bad, v, 0, dir="+"), 0)
    check("inverse determinant limit on full rank design", sp.limit(1/good, v, 0, dir="+"), 0)

    payload = {
        "problem_id": "approach-identifiability-population-pharmaco-01038psp201325",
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
