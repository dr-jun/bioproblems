#!/usr/bin/env python3
"""Knauer, Stiehl and Marciniak-Czochra, arXiv:1812.02017, M1*–M3* and ratio bounds.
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
    a, b, p, d, q, x, y, z, r, s, M = sp.symbols("a b p d q x y z r s M", positive=True)
    dx = (2*a*q-1)*x
    dy = (2*b*q-1)*p*y+2*(1-a*q)*x
    dz = 2*(1-b*q)*p*y-d*z
    dr = r*((2*a*q-1)-(2*b*q-1)*p-2*(1-a*q)*r)
    ds = s*((2*b*q-1)*p+d+2*(1-a*q)*r-2*(1-b*q)*p*s)
    ratios = {r: x/y, s: y/z}
    check("first quotient derivative", (dx*y-x*dy)/y**2, dr.subs(ratios))
    check("second quotient derivative", (dy*z-y*dz)/z**2, ds.subs(ratios))
    check("total cell balance", dx+dy+dz, x+p*y-d*z)
    B1 = (1+p)/(2*(1-a))
    B2 = (p+d+2*B1)/(2*(1-b))
    C = (p+d+2*M)/(2*(1-b)*p)
    P1 = (1+p-2*(1-a)*r)*r
    P2 = (p+d+2*M-2*(1-b)*p*s)*s
    check("first threshold equality", P1.subs(r,B1), 0)
    check("second threshold equality", P2.subs(s,C), 0)
    check("first upper margin", (P1-dr)/r, 2*(1-a*q)+2*b*q*p+2*a*(1-q)*r)
    check("second upper margin", (P2-ds)/s, 2*p*(1-b*q)+2*(M-r)+2*a*q*r+2*b*(1-q)*p*s)
    check("scale repair", C.subs(M,B1)*p, B2)
    w = {a:R(3,4), b:R(1,2), p:R(1,5), d:1, q:R(1,2), x:14, y:7, z:1}
    check("first threshold", B1.subs(w), R(12,5))
    check("published second threshold", B2.subs(w), 6)
    check("true positive drift at s=7", ((dy*z-y*dz)/z**2).subs(w), R(91,10))
    check("published negative bound", ((p+d+2*B1-2*(1-b)*s)*s).subs(s,7).subs(w), -7)
    check("corrected threshold for M=B1", C.subs(M,B1).subs(w), 30)
    check("negative drift at corrected barrier", ds.subs({r:2,s:30}).subs(w), -168)

    payload = {
        "problem_id": "oscillations-white-blood-cell-production-181202017",
        "source_sha256": "025e606ca90a9eef2f06cff06cf2dcb6dcd0ccf132a34fcf0fac7c1bbfea41a3",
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
