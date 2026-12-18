#!/usr/bin/env python3
"""PMC12738628.1, (1)–(10), double zero in the proof of Theorem 2.4."""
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

    C,T,M,r,b,g,a,L,k,v,p,e,w,z = sp.symbols("C T M r b gamma alpha L beta delta rho eta omega z")
    F = sp.Matrix([r*C*(1-b*C)*(C-g)-a*C*T,L*C+k*M*T-v*T,p-e*M-w*C*M])
    h = e+w*C
    d = v*h-k*p
    Q = r*(1-b*C)*(C-g)*d-a*L*h*C
    for i, expr in enumerate(F.subs({M:p/h,T:L*h*C/d})):
        check(f"elimination row {i+1}", expr, C*Q/d if i == 0 else 0)
    J = F.jacobian([C,T,M])
    check("growth slope", J[0,0], -r*(g+C*(-2+3*b*C-2*b*g))-a*T)
    m = sum(J.extract(I,I).det() for I in ([0,1],[0,2],[1,2]))
    poly = J.charpoly(z).as_expr()
    check("characteristic polynomial", poly, z**3-J.trace()*z**2+m*z-J.det())
    check("constant coefficient",poly.subs(z,0),-J.det())
    check("linear coefficient",poly.diff(z).subs(z,0),m)
    pt = {r:14,b:sp.S.Half,g:sp.Rational(3,7),a:4,L:2,k:1,v:3,p:2,e:1,w:1,C:1,T:1,M:1}
    check("strict margin at zero cancer", (v*e-k*p).subs(pt), 1)
    check("denominator", d.subs(pt), 4)
    check("steady state", F.subs(pt).dot(F.subs(pt)), 0)
    check("cubic stationary root", Q.subs(pt), 0)
    check("cubic tangency", Q.diff(C).subs(pt), 0)
    check("determinant", J.subs(pt).det(), 0)
    check("minor sum", m.subs(pt), 0)
    check("trace", J.subs(pt).trace(), -1)
    check("exactly two zero roots", poly.subs(pt), z**2*(z+1))
    check("kernel dimension", 3-J.subs(pt).rank(), 1)

    payload = {
        "problem_id": "immune-modulation-tumor-microenvironment-bif-11538025015743",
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
