#!/usr/bin/env python3
"""Exact symbolic checks for arXiv:1902.01481, eq2.2, eq2.5–6, eq3.13–14, Table 1."""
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

    p, q, u, m, d, k = sp.symbols("p q u m d k", positive=True)
    rate = k*p/(1+u+q)-d*m
    correct = sp.solve(rate, m)[0]
    printed = k/d*q/(1+u+q)
    check("balance from the printed ODE", correct, k*p/(d*(1+u+q)))
    check("residual of reduced marker", rate.subs(m, printed), k*(p-q)/(1+u+q))
    # Nominal entries in Table 1. Test the marker subsystem, not the SAA balance.
    for label, a, K, n, Ku, nu, prod in [
        ("MYOD1", 3, 12, 20, 3, 60, 5),
        ("RUNX2", 4, 16, 45, sp.Rational(9,2), 55, 2),
    ]:
        y = 4*a
        pt = {p:(a/sp.Integer(K))**n, q:(y/sp.Integer(K))**n,
              u:(sp.Integer(a)/Ku)**nu, k:prod, d:1}
        check(label+" ratio", (printed/correct).subs(pt), 4**n)
        check(label+" corrected rate", rate.subs(m, correct).subs(pt), 0)
        residual = rate.subs(m, printed).subs(pt)
        if residual >= 0:
            raise ValueError(label)
        check(label+" printed residual", residual, prod*(pt[p]-1)/(2+pt[u]))

    payload = {
        "problem_id": "numerical-mechanotransduction-dynamical-reveal-190201481",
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
