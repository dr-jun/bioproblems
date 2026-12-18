#!/usr/bin/env python3
"""Offline checks for 10.1007/s00280-013-2208-8.
Source snapshot https://pmc-oa-opendata.s3.amazonaws.com/PMC3718992.1/PMC3718992.1.xml
The source hash is for the XML or LaTeX archive as downloaded.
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
        zero = sp.zeros(*residual.shape) if isinstance(residual, sp.MatrixBase) else 0
        if residual != zero:
            raise ArithmeticError(f"{name}: residual {residual}")
        checks.append({"name": name, "expected": str(expected), "ok": True})

    # Assemble all sixteen derivatives directly, without assuming telescoping.
    a,b,k,l,h,f = sp.symbols("a b k l h f")
    x = sp.Matrix(4,4,lambda i,j: sp.Symbol(f"x{i}{j}"))
    v = h*x[0,0]
    def cell(i,j,fix):
        if i == j == 0:
            return f-(a+b)*x[0,0]-(v if fix else v*x[0,0])
        u = ((a if i==1 else k)*x[i-1,j]-k*x[i,j] if i else
             (-a*x[i,j] if fix else 0))
        w = ((b if j==1 else l)*x[i,j-1]-l*x[i,j] if j else
             (-b*x[i,j] if fix else 0))
        return u+w+(v if i==j==1 else 0)

    old = sp.Matrix(4,4,lambda i,j: cell(i,j,False))
    new = sp.Matrix(4,4,lambda i,j: cell(i,j,True))
    expected = f-k*sum(x[3,:])-l*sum(x[:,3])
    defect = a*sum(x[0,1:])+b*sum(x[1:,0])+v*(1-x[0,0])
    check("all printed compartments",sum(old)-expected,defect)
    check("all repaired compartments",sum(new),expected)
    check("only joint transfer", (sum(old)-expected).subs(
          {**dict.fromkeys(x,0),x[0,0]:2,h:1}),-2)
    check("only axis influx", (sum(old)-expected).subs(
          {**dict.fromkeys(x,0),x[0,0]:1,x[0,1]:2,h:0,a:1}),2)
    check("empty receiving cell",new[1,1].subs(
          {**dict.fromkeys(x,0),x[0,0]:2,h:-R(1,2)}),-1)
    for i in range(4):
        for j in range(4):
            check(f"net coefficient {i},{j}",sp.diff(sum(new),x[i,j]),
                  -k*int(i==3)-l*int(j==3))
    # A suggested lower cap on the signed transfer at the receiving face.
    w = a*x[0,1]+b*x[1,0]
    z = sp.Max(v,-w)
    clipped = new.copy()
    clipped[0,0] = f-(a+b)*x[0,0]-z
    clipped[1,1] = w-(k+l)*x[1,1]+z
    check("redistribution after clipping",sum(clipped),expected)
    check("lower cap active",(w+z).subs({x[0,0]:2,h:-1,a:1,b:1,x[0,1]:1,x[1,0]:0}),0)

    data = {
        "problem_id": "predictive-pharmacokinetic-pharmacodyn-s0028001322088",
        "source_sha256": "4a336c30c9d6c475b56aa8c806b251837a6d7c1fb6ccd2ed6b0f13e97742c301",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": checks,
    }
    raw = json.dumps(data, sort_keys=True, indent=2).encode()
    data["sha256"] = hashlib.sha256(raw).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(
        json.dumps(data, indent=2) + "\n", encoding="utf-8"
    )
    print(f"OK {data['problem_id']} {len(checks)} checks {data['sha256'][:16]}")


if __name__ == "__main__":
    main()
