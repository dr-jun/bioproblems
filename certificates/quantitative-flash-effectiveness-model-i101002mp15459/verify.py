#!/usr/bin/env python3
"""Exact offline checks for PMC9305944 (10.1002/mp.15459).
Triggering FLASH, displays 0001–0003, Parameters and Fig. 6a.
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

    f, x, y, ref, d, t, D, R0 = sp.symbols("f x y ref d t D R0",positive=True)
    paper = y+(1-f)*x
    weighted = y+f*x
    red = 1-weighted/(x+y)
    check("rate trigger margin", (d/t-R0)*t,d-t*R0)
    check("rate equality", (d/t).subs({d:5,t:R(1,8)}),40)
    check("discrepancy",paper-weighted,(1-2*f)*x)
    check("agreement FEF",sp.solve(paper-weighted,f)[0],R(1,2))
    check("retained factor reduction",red,(1-f)*x/(x+y))
    check("upper bound slack",1-f-red,(1-f)*y/(x+y))
    check("all marked, printed reduction",(1-paper/(x+y)).subs({f:R(67,100),y:0}), R(67,100))
    check("all marked, retained-factor reduction",red.subs({f:R(67,100),y:0}), R(33,100))
    check("unmarked only",red.subs(x,0),0)
    check("factor derivative",red.diff(f),-x/(x+y))
    check("comparison with reference plan", (1-weighted/ref)*ref, (1-f)*x-(x+y-ref))
    check("within-plan gain can coexist with reference loss",(1-weighted/ref).subs({x:3,y:7,f:R(67,100),ref:8}),-R(101,800))
    check("increment sum",sum(v*(R(67,100) if m else 1) for v,m in [(2,True),(7,False),(1,True)]),R(901,100))

    data = {
        "problem_id": "quantitative-flash-effectiveness-model-i101002mp15459",
        "source_sha256": {
            "https://pmc-oa-opendata.s3.amazonaws.com/PMC9305944.1/PMC9305944.1.xml": "71c0d3352e659163b3e9f7bb1ef0775701a3443600441ed1c0f0c5d0ed5404a6"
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
