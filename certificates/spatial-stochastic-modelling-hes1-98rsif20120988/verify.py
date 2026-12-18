#!/usr/bin/env python3
"""Exact offline checks for PMC3565746 (10.1098/rsif.2012.0988).
§2, Eqs. (2.1)–(2.2), Fig. 2.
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

    a, b, z = sp.symbols("a b z", positive=True)
    p = a/(a+b)
    k, n = sp.symbols("k n", integer=True, nonnegative=True)
    # Forward and reverse rates of the second-voxel count.
    up, down = a*(n-k), b*k
    check("conditional mean drift", up-down, (a+b)*(n*p-k))
    check("conditional second jump moment", up+down, a*n+(b-a)*k)
    check("adjacent ratio at interior edges", (n-k)/(k+1)*p/(1-p), up/(b*(k+1)))
    # From E[L k^2]=0 and E[k]=np, solve independently for the variance.
    v = sp.Symbol("v")
    second = sp.expand(up*(2*k+1)+down*(1-2*k))
    check("variance from generator", sp.solve(second.xreplace({k**2: v+(n*p)**2, k: n*p}),v)[0], n*p*(1-p))
    # Independently build the forward generator and stationary vector.
    for size in (1, 2, 5, 9):
        G = sp.zeros(size+1)
        for j in range(size+1):
            if j < size:
                G[j+1,j] = size-j
            if j > 0:
                G[j-1,j] = 2*j
            G[j,j] = -(size+j)
        F = sp.Poly(((2+z)/3)**size,z)
        w = sp.Matrix([F.nth(j) for j in range(size+1)])
        check(f"stationary residual N={size}", (G*w).dot(G*w), 0)
        check(f"kernel dimension N={size}", len(G.nullspace()), 1)
        check(f"mean N={size}", F.diff().eval(1), R(size,3))
        check(f"total N={size}", sum(w), 1)

    data = {
        "problem_id": "spatial-stochastic-modelling-hes1-98rsif20120988",
        "source_sha256": {
            "https://pmc-oa-opendata.s3.amazonaws.com/PMC3565746.1/PMC3565746.1.xml": "effc23066d3df31a4fb82b3bc03b72181b3dfb47ed2cb16d9481503b8e5e8ff9",
            "https://pmc-oa-opendata.s3.amazonaws.com/PMC3565746.1/rsif20120988-e1.jpg": "1fa375728be801e7a345994409f893d382495c729b10596680d1d86ba9b6bbe3",
            "https://pmc-oa-opendata.s3.amazonaws.com/PMC3565746.1/rsif20120988-e2.jpg": "e78963d6afa57f736c6f55c9a34f419d4a5f4094034e45ccbd6697666b6fdfb6"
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
