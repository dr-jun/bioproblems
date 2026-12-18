#!/usr/bin/env python3
"""Offline symbolic audit of PMC4148196 (DOI 10.1371/journal.pcbi.1003800).
XML snapshot: https://pmc-oa-opendata.s3.amazonaws.com/PMC4148196.1/PMC4148196.1.xml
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

    a, b, v, t, T, x, z = sp.symbols("a b v t T x z", positive=True)
    tau = sp.log(b/(a*v))/a
    early = v*sp.exp(a*t)
    late = b/a+b*(t-tau)
    check("initial volume", early.subs(t, 0), v)
    check("early ODE", early.diff(t), a*early)
    check("late ODE", late.diff(t), b)
    check("no jump", (early-late).subs(t, tau), 0)
    check("slope matched", early.diff(t).subs(t, tau), b)
    check("curvature jump", (early-late).diff(t, 2).subs(t, tau), a*b)
    check("zero transition", tau.subs(b, a*v), 0)
    check("negative switch", tau.subs({v:1,a:2,b:1}), -sp.log(2)/2)
    check("gap", sp.expand_power_exp((early-late).subs(t,tau+x/a)), b/a*(sp.exp(x)-1-x))
    # Euler-Lotka transform of an exponential lifetime with mean T
    renew = 2*sp.integrate(sp.exp(-z*t)*sp.exp(-t/T)/T, (t,0,sp.oo))
    check("renewal transform", renew, 2/(1+z*T))
    check("correct exponential rate", renew.subs(z,1/T), 1)
    check("fixed-lifetime doubling", 2*sp.exp(-sp.log(2)/T*T), 1)
    check("unit-mean exponential growth at t=1", early.subs({v:1,a:1,t:1}), sp.E)

    data = {
        "problem_id": "classical-mathematical-description-predictio-nalpcbi1003800",
        "source_sha256": "097fcf834ac67cd62b1729bd8126301a329b875181df9ebec2cb349a1979546c",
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
