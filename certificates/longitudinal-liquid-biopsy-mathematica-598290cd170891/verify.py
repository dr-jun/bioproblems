#!/usr/bin/env python3
"""Offline symbolic audit of PMC6380469 (DOI 10.1158/2159-8290.cd-17-0891).
XML snapshot: https://pmc-oa-opendata.s3.amazonaws.com/PMC6380469.1/PMC6380469.1.xml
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

    s, r, a, b, t, z = sp.symbols("s r a b t z", positive=True)
    S, Rr = s*sp.exp(-a*t), r*sp.exp(b*t)
    N = S+Rr
    d = N.diff(t)
    check("baseline", N.subs(t,0), s+r)
    check("initial slope", d.subs(t,0), b*r-a*s)
    check("weighted rate", d, b*Rr-a*S)
    check("strict curvature", d.diff(t), a**2*S+b**2*Rr)
    check("slope zero after rescaling", sp.expand_power_exp(sp.expand(d*sp.exp(a*t))), b*r*sp.exp((a+b)*t)-a*s)
    tau = sp.log(a*s/(b*r))/(a+b)
    check("nadir equation", sp.exp((a+b)*tau), a*s/(b*r))
    check("rate sensitivity to ln s", s*tau.diff(s), 1/(a+b))
    check("rate sensitivity to ln r", r*tau.diff(r), -1/(a+b))
    check("resistant fraction at nadir", (Rr/N).subs(sp.exp(b*t), a*S/(b*r)), a/(a+b))
    check("curvature at nadir", (N.diff(t,2)-a*b*N).subs(sp.exp(b*t), a*S/(b*r)), 0)
    check("U example", N.subs({s:4,r:1,a:1,b:1,t:sp.log(2)}), 4)
    check("boundary example", d.subs({s:1,r:2,a:1,b:1,t:0}), 1)
    check("component from two observations", (d+a*N)/(a+b), Rr)

    data = {
        "problem_id": "longitudinal-liquid-biopsy-mathematica-598290cd170891",
        "source_sha256": "5eb82047d9b2600f112568fa174cf94b056dd48db28050e1f96f55538ed869d4",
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
