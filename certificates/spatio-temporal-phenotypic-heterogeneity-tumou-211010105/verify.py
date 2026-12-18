#!/usr/bin/env python3
"""Offline checks for 10.1016/j.jtbi.2022.111248.
Source snapshot https://arxiv.org/src/2110.10105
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

    s,c,d,a,b,r,phi = sp.symbols("s c d a b r phi",positive=True)
    p0,p1,k0,k1,g0,g1,h = R(1,200),R(1,50),R(1,20),R(3,10),R(1,100),R(1,25),R(11,20)
    def peak(p,k):
        return p*c**4/(k**4+c**4)

    P = peak(p0,k0)*sp.exp(-s**2/g0)+peak(p1,k1)*sp.exp(-(s-h)**2/g1)
    for j,(p,k) in enumerate([(p0,k0),(p1,k1)]):
        check(f"oxygen derivative {j}",peak(p,k).diff(c),4*p*c**3*k**4/(k**4+c**4)**2)
        check(f"half rate {j}",peak(p,k).subs(c,k),p/2)
        check(f"zero oxygen {j}",peak(p,k).subs(c,0),0)
    A,B = [peak(p,k).subs(c,1) for p,k in [(p0,k0),(p1,k1)]]
    U = A+B
    value = P.subs({s:h,c:1})
    check("second center",value,A*sp.exp(-R(121,4))+B)
    check("positive discarded tail",sp.sign(sp.simplify(value-B)),1)
    check("second term at center",B,R(200,10081))
    check("literal peak exceeded",sp.sign(B-p0),1)
    check("sensitizer exceeds two",sp.sign(1+B/p0-2),1)
    check("sum envelope below 1/40",sp.sign(R(1,40)-U),1)
    check("left center derivative",P.diff(s).subs({s:0,c:1}),2*h*B*sp.exp(-h**2/g1)/g1)
    check("right center derivative",P.diff(s).subs({s:h,c:1}),-2*h*A*sp.exp(-h**2/g0)/g0)
    check("fixed other factors OER scaling",-a/r*(r*d)-b/r**2*(r*d)**2,-a*d-b*d**2)

    data = {
        "problem_id": "spatio-temporal-phenotypic-heterogeneity-tumou-211010105",
        "source_sha256": "8ba716d7bea57ffa7dd62d68cc5076e9d0d0c54c1f3b8fd506f8b1a41d771843",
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
