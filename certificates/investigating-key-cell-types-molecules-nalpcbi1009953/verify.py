#!/usr/bin/env python3
"""Exact offline checks for PMC8959189 (10.1371/journal.pcbi.1009953).
Mouse data analysis, displays e018–e020, Tables 1–2, Eqs. (1)–(4).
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

    a, r, u, v, w, size, T = sp.symbols("alpha r u v w size T", positive=True)
    S = r+u+v+w
    printed = a/25*S/(S/4)
    indexed = [a/25*x/(S/4) for x in (r,u,v,w)]
    check("printed constant", printed,4*a/25)
    check("printed sensitivity",printed.diff(r),0)
    check("indexed mean",sum(indexed)/4,a/25)
    check("own sensitivity",indexed[0].diff(r),4*a*(u+v+w)/(25*S**2))
    check("other sensitivity",indexed[0].diff(u),-4*a*r/(25*S**2))
    N = a*size/(T/4)
    I = indexed[0]
    C = R(191,192)*(N-I)
    D = C/191
    check("mass partition",C+D+I,N)
    check("fraction of residual",C/(N-I),R(191,192))
    check("cancer to necrotic ratio",C/D,191)
    check("feasibility threshold", (N-I)*25*T*S/(4*a),25*size*S-T*r)
    check("flat ratios, printed",printed.subs(a,45),R(36,5))
    check("flat ratios, indexed",I.subs({a:45,r:1,u:1,v:1,w:1}),R(9,5))
    check("cancer share for flat inputs",C.subs({a:45,r:1,u:1,v:1,w:1,size:1,T:4}),R(1719,40))
    # Table 2, Mouse 1. Add the eight displayed immune entries at two time points.
    totals = [sum(map(R,line.split())) for line in (
        "18.91552 0.180307 0.001385 0.120725 13.04028 0.498882 6.767523 7.386616",
        "6.771898 0.673464 4.279462 0.001385 8.607666 0.001385 6.115784 15.72747")]
    check("table day 0 sum, rounded to 5 places", sp.floor(totals[0]*100000+R(1,2)),4691124)
    check("table day 14 sum, rounded to 5 places", sp.floor(totals[1]*100000+R(1,2)),4217851)
    A, n, h, c, f, dn, dh, dc, df = sp.symbols("A n h c f dn dh dc df")
    check("T lineage balance", A-(h+c+f+dn)*n+h*n-dh+c*n-dc+f*n-df,A-dn*n-dh-dc-df)

    data = {
        "problem_id": "investigating-key-cell-types-molecules-nalpcbi1009953",
        "source_sha256": {
            "https://pmc-oa-opendata.s3.amazonaws.com/PMC8959189.1/PMC8959189.1.xml": "44646724ccc6ef4edcf15a16e947d0b6f895dc80271014d22334772a7000ccca"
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
