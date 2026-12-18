#!/usr/bin/env python3
"""Goto and Kaneko, arXiv:1303.7319, Eq. 2 and alpha before Eq. 3.
Run offline with SymPy. The source hash identifies the raw archive or JATS XML.
"""
import hashlib
import json
from pathlib import Path

import sympy as sp


def main():
    checks = []

    def check(name, actual, expected):
        residual = sp.simplify(actual - expected)
        zero = sp.zeros(*residual.shape) if isinstance(residual, sp.MatrixBase) else 0
        if residual != zero:
            raise ArithmeticError(f"{name}: {actual} != {expected}")
        checks.append({"name": name, "expected": str(expected), "ok": True})

    R = sp.Rational
    D, z, n = sp.symbols("D z n", positive=True)
    S, y, u = sp.symbols("S y u", real=True)
    literal = D/n*(S-y)
    mix = D*(S/n-y)
    check("per-cell bias", literal-mix, D*(n-1)*y/n)
    check("literal pair difference", literal-literal.subs(y,u), -D*(y-u)/n)
    check("corrected pair difference", mix-mix.subs(y,u), -D*(y-u))
    check("synchronized literal", literal.subs({S: n*z, y: z}), D*(n-1)*z/n)
    check("synchronized corrected", mix.subs({S: n*z, y: z}), 0)
    check("two-cell witness", literal.subs({D: 2, S: 1, n: 2, y: R(1,2)}), R(1,2))
    for size in (2, 3, 5):
        J = sp.ones(size, size)
        P = J/size
        L = D*(P-sp.eye(size))
        bad = D*(J-sp.eye(size))/size
        e = sp.ones(size, 1)
        check(f"mass conservation n={size}", L*e, sp.zeros(size, 1))
        check(f"mean mode leakage n={size}", bad*e, D*R(size-1,size)*e)
        check(f"contraction polynomial n={size}", L*L, -D*L)
        check(f"exact propagator at zero n={size}", (P+sp.exp(-D*z)*(sp.eye(size)-P)).subs(z,0), sp.eye(size))
        U = P+sp.exp(-D*z)*(sp.eye(size)-P)
        check(f"propagator equation n={size}", U.diff(z), L*U)

    payload = {
        "problem_id": "minimal-stem-cell-differentiation-13037319",
        "source_sha256": "f7baeb1b30b2b1c9b353b20d23eae16624b12af24d73bda5d108f1e26f41fcbf",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": checks,
    }
    raw = json.dumps(payload, sort_keys=True, indent=2).encode()
    payload["sha256"] = hashlib.sha256(raw).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(
        json.dumps(payload, indent=2) + "\n", encoding="utf-8"
    )
    print(f"OK {payload['problem_id']} {len(checks)} checks {payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
