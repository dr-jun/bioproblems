#!/usr/bin/env python3
"""Offline symbolic audit of PMC7186159 (DOI 10.1007/s00262-020-02504-z).
XML snapshot: https://pmc-oa-opendata.s3.amazonaws.com/PMC7186159.1/PMC7186159.1.xml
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

    x,y,z,a,b,c,k,Q = sp.symbols("x y z a b c k Q", positive=True)
    v = sp.Matrix([x,y,z])
    # Three sites with symmetric conductances a,b,c and one vessel.
    L = sp.Matrix([[a+c,-a,-c],[-a,a+b,-b],[-c,-b,b+c]])
    source = sp.Matrix([Q,0,0])
    f = source-L*v-k*v
    check("total flux", sum(f), Q-k*(x+y+z))
    check("quadratic dissipation", (v.T*L*v)[0], a*(x-y)**2+b*(y-z)**2+c*(z-x)**2)
    A = L+k*sp.eye(3)
    check("determinant", A.det(), k*(k**2+2*k*(a+b+c)+3*(a*b+b*c+c*a)))
    u = A.inv()*source
    check("steady sum", sum(u), Q/k)
    for i in range(3):
        check(f"site {i} residual", (A*u-source)[i], 0)
        check(f"uniform network {i}", u[i].subs({a:1,b:1,c:1,k:1,Q:4}), [2,1,1][i])
    check("source gradient", u[0]-u[1], Q*(k+2*b+c)*k/A.det())
    check("source derivative of total", sum(u).diff(Q), 1/k)

    data = {
        "problem_id": "nonlinear-response-cancer-nanotherapy-0026202002504z",
        "source_sha256": "77cce08c9781857ac770f21c129eab2a0d11d45c2f615178826c1e1a45f63793",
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
