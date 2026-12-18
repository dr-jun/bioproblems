#!/usr/bin/env python3
"""Iida and Okada, PMC11119661, Eqs. 1–4. Pseudotime fixed for x derivatives.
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
    x, t, K, a, b, c, d = sp.symbols("x t K a b c d", positive=True)
    # For power 1 the Gauss function in Eq. 4 reduces exactly to a log.
    P = x**2/(2*K)*sp.hyper([1, 2], [3], -x/K)
    H = x-K*sp.log(1+x/K)
    check("Gauss primitive at power one", sp.hyperexpand(P), H)
    check("primitive derivative", H.diff(x), x/(K+x))
    A, B = a*t/(t+1), b*t/(t+1)
    U = (A-B)*H + c*x-d*x**2/2
    F = (A-B)*x/(x+K) + c-d*x
    check("literal potential slope", U.diff(x), F)
    check("negative-gradient residual", -U.diff(x)-F, -2*F)
    point = {a: 4, b: 2, c: 1, d: 1, x: 1, t: 1, K: 1}
    check("Eq. 2 at witness", F.subs(point), R(1, 2))
    check("Eq. 3 with Eq. 4 at witness", -U.diff(x).subs(point), -R(1, 2))
    V = -U
    check("corrected drift", -V.diff(x), F)
    check("frozen time dissipation", V.diff(x)*F, -F**2)
    check("moving landscape correction", V.diff(t), -(a-b)*H/(t+1)**2)
    check("symmetric cancellation at fixed point", F.subs({b: a, x: c/d}), 0)
    # Independent Taylor check on |x^k/K|<1. The n-th term of the
    # Gauss series differentiates to the matching geometric-series term.
    n, k = sp.symbols("n k", integer=True, positive=True)
    beta = 1 + 1/k
    check("Pochhammer quotient", sp.rf(beta,n)/sp.rf(beta+1,n), beta/(beta+n))
    term = (x**(k+1)/(K*(k+1))) * beta/(beta+n) * (-x**k/K)**n
    check("general coefficient derivative", sp.powsimp(term.diff(x)), x**k/K*(-x**k/K)**n)
    check("constant coefficient derivative", (x**(k+1)/(K*(k+1))).diff(x), x**k/K)

    payload = {
        "problem_id": "identifying-key-regulatory-genes-drug-ancers16101884",
        "source_sha256": "ec8ad618cf15fa0ff8a309fdc1e6e9fba9e62f56f721164ab0f97055263b8c10",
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
