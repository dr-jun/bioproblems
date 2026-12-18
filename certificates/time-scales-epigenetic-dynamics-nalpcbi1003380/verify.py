#!/usr/bin/env python3
"""Offline symbolic audit of PMC3861442 (DOI 10.1371/journal.pcbi.1003380).
XML snapshot: https://pmc-oa-opendata.s3.amazonaws.com/PMC3861442.1/PMC3861442.1.xml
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

    m,q,g,k,x,y,n,z = sp.symbols("m q g k x y n z", positive=True)
    A = 2*g*((x+n)**2-x**2)+k*x*((x-1)**2-x**2)
    check("first jump moment", 2*g*((x+n)-x)+k*x*((x-1)-x), 2*g*n-k*x)
    check("second jump moment", A, 2*g*(2*x*n+n**2)+k*(x-2*x**2))
    pgf = sp.exp(m*(z-1))
    check("Poisson mean", pgf.diff(z).subs(z,1), m)
    check("raw second moment", (pgf.diff(z,2)+pgf.diff(z)).subs(z,1), m**2+m)
    d = 2*g*m-k*x
    d2 = 2*g*(2*m*x+q)+k*(x-2*y)
    sol = sp.solve([d,d2],(x,y),dict=True)[0]
    var = (y-x**2).subs(sol)
    check("mean", sol[x], 2*g*m/k)
    check("variance", var, g*(q+m)/k)
    check("Fano Poisson", var.subs(q,m**2+m)/sol[x], 1+m/2)
    check("deterministic bursts", var.subs(q,m**2)/sol[x], (m+1)/2)
    check("variance excess", var.subs(q,m**2+m)-var.subs(q,m**2), g*m/k)
    check("scale ambiguity", sol[y].subs({g:3*g,k:3*k}, simultaneous=True), sol[y])
    check("witness", sol[y].subs({g:1,k:2,m:2,q:6}),8)
    check("burst inverse", 2*(var.subs(q,m**2+m)/sol[x]-1),m)

    data = {
        "problem_id": "time-scales-epigenetic-dynamics-nalpcbi1003380",
        "source_sha256": "5be457ec0110a2a97dd4347039e949e93d94e0832e2a3e5026423ea23dc14820",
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
