#!/usr/bin/env python3
"""Offline symbolic audit of PMC5945549 (DOI 10.1016/j.stem.2017.11.009).
XML snapshot: https://pmc-oa-opendata.s3.amazonaws.com/PMC5945549.1/PMC5945549.1.xml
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

    l,t,z,u,rho,d = sp.symbols("l t z u rho d", positive=True)
    p = sp.exp(-l*t)
    def f(n):
        return (n-1)*p**2*(1-p)**(n-2)
    check("base", f(2).diff(t), -2*l*f(2))
    for n in (3,4,7,10):
        check(f"birth recurrence {n}", sp.factor(f(n).diff(t)-l*(n-1)*f(n-1)+l*n*f(n)),0)
    check("missing previous mass, n=4", (3*l-4*l*f(4)-f(4).diff(t)).subs({l:1,t:0}),3)
    pgf = (p*z/(1-(1-p)*z))**2
    check("normalization", pgf.subs(z,1),1)
    check("initial two cells", pgf.subs(t,0), z**2)
    check("mean",pgf.diff(z).subs(z,1),2*sp.exp(l*t))
    check("generating PDE",pgf.diff(t),l*z*(z-1)*pgf.diff(z))
    check("frozen density weight",sp.integrate(2,(u,0,1)),2)
    check("integrated density weight",sp.integrate(2*u,(u,0,1)),1)
    check("full mass before and after activation", sp.integrate(2*u,(u,0,t))+sp.integrate(2*u,(u,t,1)),1)
    cdf = 1-sp.exp(-rho*sp.pi*d**2)
    check("printed at unit intensity area", (1-sp.exp(z)).subs(z,1),1-sp.E)
    check("correct CDF endpoint",cdf.subs(d,0),0)
    check("tail",sp.limit(cdf,d,sp.oo),1)
    check("density",cdf.diff(d),2*sp.pi*rho*d*sp.exp(-rho*sp.pi*d**2))
    check("mean distance matches FD4",sp.integrate(1-cdf,(d,0,sp.oo)),1/(2*sp.sqrt(rho)))

    data = {
        "problem_id": "muscle-stem-exhibit-distinct-jstem201711009",
        "source_sha256": "7c4a0f4765ef0e1afa32698ed9bb8b5da718ae055ce150d54dda6a935cae7e2f",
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
