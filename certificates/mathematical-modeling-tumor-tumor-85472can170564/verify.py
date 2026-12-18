#!/usr/bin/env python3
"""Exact offline checks for PMC5600871 (10.1158/0008-5472.can-17-0564).
Single tumor growth subsection, display FD1 near Fig. 5A–B.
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

    v, a, k, t, b, g, d = sp.symbols("v a k t beta gamma shift",positive=True)
    P = v*sp.exp((a-k)*t)
    Q = k*(P-v)/(a-k)
    V = P+Q
    check("initial active",P.subs(t,0),v)
    check("initial resting",Q.subs(t,0),0)
    check("active ODE",P.diff(t),(a-k)*P)
    check("resting ODE",Q.diff(t),k*P)
    check("total derivative",V.diff(t),a*P)
    check("initial rate",V.diff(t).subs(t,0)/v,a)
    check("recover transfer",a-V.diff(t,2)/V.diff(t),k)
    check("critical limit",sp.limit(V,k,a),v+a*v*t)
    check("indistinguishable transfer split",V.subs(k,b+g)-V.subs(k,(b+d)+(g-d)),0)
    check("plateau gap",k*v/(k-a)-V,a*P/(k-a))
    check("subcritical limit",sp.limit(V.subs(k,a+d),t,sp.oo),(a+d)*v/d)
    check("growth at criticality",sp.diff(v+a*v*t,t),a*v)
    check("finite example",V.subs({a:1,k:2,v:4,t:sp.log(2)}),6)
    check("relative growth derivative",(V.diff(t)/V).diff(t),V.diff(t)/V*((a-k)-V.diff(t)/V))

    data = {
        "problem_id": "mathematical-modeling-tumor-tumor-85472can170564",
        "source_sha256": {
            "https://pmc-oa-opendata.s3.amazonaws.com/PMC5600871.1/PMC5600871.1.xml": "5b0e3075225f7cd7bf97de5b036eaba394aca0476726fcbc7640c7e3ffa03a3c"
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
