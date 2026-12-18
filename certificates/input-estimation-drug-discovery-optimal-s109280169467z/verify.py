#!/usr/bin/env python3
"""Exact offline checks for PMC4791487 (10.1007/s10928-016-9467-z).
Case Study 1, Fig. 2 and Eqs. (15)–(17).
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

    v,w,q,c,k,l,s,p,t,b,u,z = sp.symbols("Vc Vt Q CL kon koff capacity Cp Ct Cb u shift",positive=True)
    j = k*p*(s-b)-l*b
    dp = u/v-(c/v+q/v)*p+q*t/v-j
    dt = q*(p-t)/w
    check("amount balance", v*(dp+j)+w*dt,u-c*p)
    check("inverse",v*(dp+j)+c*p+q*(p-t),u)
    check("hidden tissue ambiguity",dp.xreplace({t:t+z,u:u-q*z}),dp)
    check("equilibrium tissue",sp.solve(dt,t)[0],p)
    B = sp.solve(j,b)[0]
    check("equilibrium binding",B,k*p*s/(k*p+l))
    check("free capacity",s-B,s*l/(k*p+l))
    check("sensitivity",B.diff(p),k*s*l/(k*p+l)**2)
    check("saturation",sp.limit(B,p,sp.oo),s)
    check("equilibrium plasma",dp.subs({b:B,t:p}), (u-c*p)/v)
    check("half occupancy",B.subs(p,l/k),s/2)
    check("witness",dp.subs({u:3,c:3,q:1,v:2,p:1,t:1,k:2,l:1,s:3,b:2}),0)
    # Compare two derivatives of the plasma signal along a constant input.
    ddp = dp.diff(p)*dp+dp.diff(t)*dt+dp.diff(b)*j
    check("curvature separates shifted state",ddp.xreplace({t:t+z,u:u-q*z})-ddp,-q**2*z/(v*w))
    check("tissue shift example",(-q**2*z/(v*w)).subs({q:1,z:1,v:2,w:4}),-R(1,8))

    data = {
        "problem_id": "input-estimation-drug-discovery-optimal-s109280169467z",
        "source_sha256": {
            "https://pmc-oa-opendata.s3.amazonaws.com/PMC4791487.1/PMC4791487.1.xml": "4d12e1dc8e0f9b06bb65f399a0ce25453a147df99ae5bf02134965ae85dbc56a"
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
