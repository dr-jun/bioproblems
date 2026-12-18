#!/usr/bin/env python3
"""Offline symbolic audit of PMC3168467 (DOI 10.1371/journal.pone.0024265).
XML snapshot: https://pmc-oa-opendata.s3.amazonaws.com/PMC3168467.1/PMC3168467.1.xml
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

    p,e,i,h,u,r,b,f = sp.symbols("p e i h u r b f", positive=True)
    j = h*r-u*b
    dr = p-j-e*r
    db = j-i*b
    d = dr+db
    bias = d-(p-i*(r+b))
    check("receptor balance", d, p-e*r-i*b)
    check("drug-specific sink with fixed blast scale", -j+db, -i*b)
    check("saturation bias", bias, (i-e)*r)
    check("normalized deficit", (i-e)*(1-f)*(r+b)-bias, (i-e)*(b-f*(r+b)))
    check("reconstruction", (p-e*(r+b)-d)/(i-e), b)
    check("equal rates", bias.subs(i,e), 0)
    check("at threshold", bias.subs({e:1,i:2,b:9,r:1}), 1)
    D = e*(u+i)+i*h
    sol = sp.solve([dr,db],(r,b),dict=True)[0]
    check("free", sol[r], p*(u+i)/D)
    check("bound", sol[b], p*h/D)
    check("steady occupancy", (b/(r+b)).subs(sol), h/(u+i+h))
    check("slope of occupancy", sp.diff(h/(u+i+h),h), (u+i)/(u+i+h)**2)
    check("high occupancy limit", sp.limit(sol[b],h,sp.oo), p/i)
    check("total derivative", (sol[r]+sol[b]).diff(h), p*(e-i)*(i+u)/D**2)

    data = {
        "problem_id": "targeted-drug-delivery-gemtuzumab-nalpone0024265",
        "source_sha256": "3029aebf3c6e10b3e876b570896f4baf73da9a2b18a0a7ae099e51cc25096c8a",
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
