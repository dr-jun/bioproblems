#!/usr/bin/env python3
"""PMC12749650.1, (1)–(10). Use g=η and γ=1."""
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

    s,r,e,m,d,a,b,x,y = sp.symbols("sigma rho eta mu delta alpha beta x y", positive=True)
    F = s+r*x*y/(e+y)-m*x*y-d*x
    G = a*y*(1-b*y)-x*y
    L = s+x*(r-d-m*e)
    P = sp.cancel(-(e+y)*F)
    check("cleared equation", P, m*x*y**2-L*y+e*(d*x-s))
    D = sp.discriminant(P,y)
    paper = L**2+4*m*x*(d*x-s)
    check("corrected discriminant", D, L**2-4*m*x*e*(d*x-s))
    check("printed minus correct", paper-D, 4*m*x*(1+e)*(d*x-s))
    check("square identity", (2*m*x*y-L)**2-D, 4*m*x*P)
    reduced = sp.Poly(sp.cancel((e+y)*F.subs(x,a*(1-b*y))/a),y)
    for i,target in enumerate([e*(s/a-d),r-d-m*e+d*b*e+s/a,-m-b*(r-d-m*e),m*b]):
        check(f"equations 3–7, y^{i}", reduced.nth(i), target)
    J = sp.Matrix([F,G]).jacobian([x,y])
    printed = -d+r*y/(e+y)-r*e*x*y/(e+y)**2-m*y
    check("J11 identity", x*J[0,0], F-s)
    check("J11 discrepancy", J[0,0]-printed, r*e*x*y/(e+y)**2)
    check("J12", J[0,1], r*x*e/(e+y)**2-m*x)
    check("J21", J[1,0], -y)
    check("J22", J[1,1], a*(1-2*b*y)-x)
    pt = {s:1,r:6,e:2,m:1,d:2,a:2,b:sp.S.Half,x:1,y:1}
    for name,expr,value in [("F",F,0),("G",G,0),("D",D,1),("D printed",paper,13),
                            ("J11",J[0,0],-1),("J11 printed",printed,-sp.Rational(7,3))]:
        check("constructed equilibrium "+name,expr.subs(pt),value)

    payload = {
        "problem_id": "impact-mild-hyperthermia-tumor-immune-41598025287197",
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
