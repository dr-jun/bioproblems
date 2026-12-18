#!/usr/bin/env python3
"""Exact offline checks for PMC7225128 (10.1242/dev.183855).
Change in pseudotime analysis (DEV183855UM1) and Results on lineage regression, Fig. 7A.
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

    x, y, a, b, e, d, s = sp.symbols("x y a b epsilon delta sigma", real=True)
    margin = lambda x,y,s: y-x+s/2
    check("affine margin", margin(a*x+b,a*y+b,a*s), a*margin(x,y,s))
    check("Methods minus Results cut", s-(-s/2), 3*s/2)
    check("adverse corner", margin(x-e,y+e,s+d)-margin(x,y,s), 2*e+d/2)
    check("favourable corner", margin(x+e,y-e,s-d)-margin(x,y,s), -2*e-d/2)
    increments = [sp.Integer(4)-3, sp.Integer(0)-3]
    avg = sum(increments)/len(increments)
    sd = sp.sqrt(sum((v-avg)**2 for v in increments)/len(increments))
    check("population standard deviation",sd,2)
    check("Methods count", sum(1 for v in increments if v < sd), 2)
    check("Results count", sum(1 for v in increments if v < -sd/2), 1)
    check("strict boundary excluded", int(bool(-1 < -sd/2)),0)
    check("positive increment flagged by Methods",int(bool(increments[0] < sd)),1)
    # Enumerate corners at a tight uncertainty bound.
    from itertools import product
    corners = [margin(4+i,1+j,2+k) for i,j,k in product([-R(1,2),R(1,2)],[-R(1,2),R(1,2)],[-2,2])]
    check("worst reaches equality", max(corners),0)
    check("minimum margin",min(corners),-4)

    data = {
        "problem_id": "aging-induces-aberrant-state-01242dev183855",
        "source_sha256": {
            "https://pmc-oa-opendata.s3.amazonaws.com/PMC7225128.1/PMC7225128.1.xml": "055cd389ca6b8c5f46d01c39769af9fee518b591cbb719ac810f9f63ab6915ba",
            "https://pmc-oa-opendata.s3.amazonaws.com/PMC7225128.1/develop-147-183855-e1.jpg": "5f39bc91f401b5b9b73da15f929bb98d9e68100d0d8f6eff19f9fd416042a70b"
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
