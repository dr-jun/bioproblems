#!/usr/bin/env python3
"""Exact offline checks for PMC5802720 (10.1038/s41467-017-02376-5).
Methods, Measuring the proportion of cells entering S phase per hour, and Equa on days 18–24.
The example inputs illustrate mathematical cases. No clinical estimation.
"""
import hashlib
import json
from pathlib import Path

import sympy as sp


def main():
    checks = []
    R = sp.Rational

    def check(name, value, expected):
        residual = sp.simplify(value - expected)
        if residual != 0:
            raise ArithmeticError(f"{name}: {residual}")
        checks.append({"name": name, "expected": str(expected), "ok": True})

    n,s,t,r,u,d = sp.symbols("n s t r u d",positive=True)
    B = s+r*n*t
    raw = B/(n*t)
    center = (B-B.subs(t,0))/(n*t)
    check("raw bias",raw-r,s/(n*t))
    if sp.limit(raw,t,0,dir="+") != sp.oo:
        raise ArithmeticError("uncentered quotient must diverge")
    checks.append({"name":"right limit with initial S cells","expected":"+infinity","ok":True})
    check("zero intercept exception",raw.subs(s,0),r)
    check("centered difference",center,r)
    check("slope",B.diff(t)/n,r)
    check("two samples",(B.subs(t,u)-B)/(n*(u-t)),r)
    check("raw numeric",raw.subs({s:10,n:100,t:R(1,2),r:R(1,50)}),R(11,50))
    check("retained positives",(s-d).subs({s:10,d:2}),8)
    check("dual gate", ((s-d+r*n*t)-(s-d))/(n*t),r)
    check("retained gate bias",((s-d)/(n*t)-r).subs({s:10,d:2,n:100,t:1,r:R(1,50)}),R(3,50))
    x,y,z,p,h = sp.symbols("x y z p h",positive=True)
    def area(a,b):
        return sp.integrate(a+(b-a)*h/72,(h,0,72))
    net = p*(area(x,y)+area(y,z))-(z-x)
    check("two intervals",net,36*p*(x+2*y+z)-(z-x))
    check("midpoint sensitivity",net.diff(y),72*p)
    check("constant burden",net.subs({y:x,z:x}),144*p*x)
    check("zero displacement rate",sp.solve(net,p)[0],(z-x)/(36*(x+2*y+z)))

    data = {
        "problem_id": "proliferation-dynamics-acute-myeloid-41467017023765",
        "source_sha256": {
            "https://pmc-oa-opendata.s3.amazonaws.com/PMC5802720.1/PMC5802720.1.xml": "f0a365812386c123bf85475e1b1aa2816a5f4032661cf47ecac1a5e416922527"
        },
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": checks,
    }
    data["sha256"] = hashlib.sha256(json.dumps(data, sort_keys=True, indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(
        json.dumps(data, indent=2) + "\n", encoding="utf-8"
    )
    print(f"OK {data['problem_id']} {len(checks)} checks {data['sha256'][:16]}")


if __name__ == "__main__":
    main()
