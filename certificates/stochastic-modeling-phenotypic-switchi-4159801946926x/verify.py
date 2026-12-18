#!/usr/bin/env python3
"""Offline symbolic audit of PMC6659620 (DOI 10.1038/s41598-019-46926-x).
XML snapshot: https://pmc-oa-opendata.s3.amazonaws.com/PMC6659620.1/PMC6659620.1.xml
Numbers used as test inputs are mathematical examples.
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
        if residual != 0:
            raise ArithmeticError(f"{name}: {residual}")
        checks.append({"name": name, "expected": str(expected), "ok": True})

    n,m,c,x,y = sp.symbols("n m c x y", positive=True)
    fano = 1-m/n+n*(n-1)/m*(c*(x-y))**2
    recover = (fano-1+m/n)*m/(n*(n-1))
    old = c*(1/x-1/y)
    check("square from (7)", recover, c**2*(x-y)**2)
    check("reciprocal error", old*x*y, -c*(x-y))
    check("ratio of squares", old**2/recover, 1/(x*y)**2)
    check("no heterogeneity", fano.subs(c,0), 1-m/n)
    check("coincident factors", recover.subs(x,y), 0)
    # A 50:50 mixture of pure populations, no switching, death rates 2 and 1.
    t = sp.log(2)
    slow, fast = sp.exp(-t), sp.exp(-2*t)
    mean = 4*(slow+fast)/2
    var = 4*(slow*(1-slow)+fast*(1-fast))/2+4*(slow-fast)**2
    v = {n:4,m:mean,c:R(1,2),x:slow,y:fast}
    check("mean", mean, R(3,2))
    check("independent binomial mixture", var/mean, R(3,4))
    check("Eq.7 mixture", fano.subs(v),var/mean)
    check("Eq.8 printed", old.subs(v),-1)
    check("Eq.9 direct", sp.exp(sp.log(recover.subs(v))/2),R(1,8))
    # Strictly positive switching in both directions: kEM=kME=2, μE=4, μM=1.
    gamma = 2+2+4+1
    alpha = sp.sqrt(gamma**2-4*(2*(4-1)+(gamma-1)))
    check("positive switching gap", alpha, 5)
    test = {x:sp.exp(-t*(gamma-alpha)/2), y:sp.exp(-t*(gamma+alpha)/2),c:R(3,10)}
    check("positive switching printed", old.subs(test), -R(186,5))
    check("positive switching repaired", abs((c*(x-y)).subs(test)), R(93,1280))

    data = {
        "problem_id": "stochastic-modeling-phenotypic-switchi-4159801946926x",
        "source_sha256": "236c627b8aa1a2da73b462298d47c833e96ece57a61629af37b97c2285a4e872",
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
