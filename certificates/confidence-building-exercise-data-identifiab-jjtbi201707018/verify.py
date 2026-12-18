#!/usr/bin/env python3
"""Offline checks for 10.1016/j.jtbi.2017.07.018.
Source snapshot https://pmc-oa-opendata.s3.amazonaws.com/PMC6007023.1/PMC6007023.1.xml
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

    l,j,a,b,d,u,p,r,x,y,q,s,t = sp.symbols("l j a b d u p r x y q s t")
    z = sp.Matrix([p,r,x,y])
    v = sp.Matrix([-l*p+j-a*p+u*x, 2*l*p-j-b*r+u*y,
                   a*p-(d+u)*x, b*r-(d+u)*y])
    slope = sum(v)
    check("Eq. 3 slope",slope,l*p-d*(x+y))
    check("Eq. 2 specialization",slope.subs({b:0,y:0}),l*p-d*x)
    check("Eq. 1 untreated",slope.subs({a:0,b:0,x:0,y:0}),l*p)
    curvature = (sp.Matrix([slope]).jacobian(z)*v)[0].subs({x:0,y:0})
    gap = sp.expand(curvature.subs({a:0,b:0})-curvature)
    check("paired curvature difference",gap,(l+d)*a*p+d*b*r)
    check("recovery rate invisible",sp.diff(gap,u),0)
    check("initial crowding cancels",sp.diff(gap,j),0)
    check("ambiguity line",gap.subs({a:a+t*d*r,b:b-t*(l+d)*p}),gap)
    obs = sp.Matrix([gap,gap.subs({p:q,r:s})])
    J = obs.jacobian([a,b])
    check("rank boundary",J.det(),(l+d)*d*(p*s-q*r))
    check("inverse under full rank",J.adjugate()*obs,J.det()*sp.Matrix([a,b]))
    check("proportional states",J.det().subs({q:2*p,s:2*r}),0)
    for a0,b0 in [(1,4),(2,2)]:
        check(f"indistinguishable {a0},{b0}",gap.subs(
            {a:a0,b:b0,l:1,d:1,p:1,r:1}),6)
    check("second assay separates pairs",obs[1].subs({l:1,d:1,q:2,s:1}),4*a+b)

    data = {
        "problem_id": "confidence-building-exercise-data-identifiab-jjtbi201707018",
        "source_sha256": "e8c9781aa2e90c5544d9614929f87022626f4f01890c629f004f61c10d39a17c",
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
