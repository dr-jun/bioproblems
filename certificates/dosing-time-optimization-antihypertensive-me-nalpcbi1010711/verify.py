#!/usr/bin/env python3
"""Offline checks for 10.1371/journal.pcbi.1010711.
Source snapshot https://pmc-oa-opendata.s3.amazonaws.com/PMC9704759.1/PMC9704759.1.xml
The source hash is for the XML or LaTeX archive as downloaded.
"""
import hashlib
import json
from pathlib import Path

import sympy as sp


def main():
    checks = []
    R = sp.Rational

    def check(name, actual, expected):
        residual = sp.simplify(actual - expected)
        zero = sp.zeros(*residual.shape) if isinstance(residual, sp.MatrixBase) else 0
        if residual != zero:
            raise ArithmeticError(f"{name}: residual {residual}")
        checks.append({"name": name, "expected": str(expected), "ok": True})

    s,c,k,n,b,u,e,i,p,o,m = sp.symbols("s c k n b u e i p o m", positive=True)
    H = c**n/(k**n+c**n)
    D = b*u-e*c
    B = m*(1-i*H)-o*p
    check("Eq. 5", D.subs({b:s*b,c:s*c}), s*D)
    check("Eqs. 6 and 7", B.subs({c:s*c,k:s*k}), B)
    check("zero radial sensitivity", c*B.diff(c)+k*B.diff(k),0)
    check("half maximum", (i*H).subs(c,k),i/2)
    check("subunit maximum", (i*H).subs({c:k,i:R(1,2)}),R(1,4))
    check("unit elasticity scale", (c*H.diff(c)).subs(c,k), n/4)
    # Nonconstant rates: a prescribed concentration, inferred input and rescaling.
    t = sp.Symbol("t",real=True)
    C = 2+sp.cos(t)
    E = 1+sp.sin(t)/4
    U = (C.diff(t)+E*C)/b
    check("time dependent elimination", s*b*U-E*s*C, (s*C).diff(t))
    r = sp.Symbol("r", positive=True)
    for count,nt in [(1,4),(2,1),(3,6)]:
        obs = count*nt
        z = sp.log(2*sp.pi)
        exact = sum(-z/2-sp.log(r) for _ in range(obs))
        printed = -nt*z/2 - obs*sp.log(r)
        check(f"normalizer offset {count}x{nt}",exact-printed,-(count-1)*nt*z/2)
        check(f"joint density {count}x{nt}",sp.exp(exact),(1/(sp.sqrt(2*sp.pi)*r))**obs)

    data = {
        "problem_id": "dosing-time-optimization-antihypertensive-me-nalpcbi1010711",
        "source_sha256": "f71c4948e350094c1a0f29731674fd491d90970084c4e5c0e0fa0b4cab5e011b",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": checks,
    }
    raw = json.dumps(data, sort_keys=True, indent=2).encode()
    data["sha256"] = hashlib.sha256(raw).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(
        json.dumps(data, indent=2) + "\n", encoding="utf-8"
    )
    print(f"OK {data['problem_id']} {len(checks)} checks {data['sha256'][:16]}")


if __name__ == "__main__":
    main()
