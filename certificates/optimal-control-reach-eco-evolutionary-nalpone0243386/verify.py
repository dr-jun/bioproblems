#!/usr/bin/env python3
"""Offline checks for 10.1371/journal.pone.0243386.
Source snapshot https://pmc-oa-opendata.s3.amazonaws.com/PMC7723267.1/PMC7723267.1.xml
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

    L, x, y, z, t, r = sp.symbols("L x y z t r")
    K, mu = 10000-9900*L,R(3,2)-L
    A = sp.Matrix([[1,R(7,10),R(4,5)],[R(2,5),1,R(3,5)],[R(1,2),2,1]])
    v = sp.Matrix([x,y,z])
    # Rates divided by the respective positive intrinsic growth constants.
    field = sp.Matrix([v[i]*(1-(A*v)[i]/cap)
                       for i,cap in enumerate([mu*y,K,10000])])
    D = 132-40*L
    Y = 100*K/D
    X = (R(4,5)-L)*Y
    sub = {x:X,y:Y,z:0}
    for j in range(3):
        check(f"resident equilibrium {j}",sp.cancel(field[j].subs(sub)),0)
    J = field.jacobian(v).subs(sub)
    f = -495*L**2+2476*L-1080
    g = 990*L**2-2422*L+612
    check("rare resistant eigenvalue",sp.cancel(10*D*J[2,2]),f)
    check("resident determinant",sp.cancel(J[:2,:2].det()),(R(4,5)-L)/mu)
    check("burden",sp.cancel(D*(X+Y-9000)),1000*g)
    root = (1238-2*sp.sqrt(249511))/495
    check("exact crossing",f.subs(L,root),0)
    check("crossing slope",f.diff(L).subs(L,root),4*sp.sqrt(249511))
    for q,sign in [(R(48278,100000),-1),(R(48279,100000),1)]:
        check(f"crossing sign {q}",sp.sign(f.subs(L,q)),sign)
    check("burden lower crossing",g.subs(L,(1211-sp.sqrt(860641))/990),0)
    check("T+ singular denominator",(mu*y).subs(y,0),0)
    ray = field[0].subs({x:r*y,z:10000,L:1})
    check("T+ directional limit",sp.limit(ray,y,0,dir="+"),-16000*r)
    check("TP crossing at resistant-only state",(1-6000/K).subs(L,R(40,99)),0)
    check("viable illustration",X.subs(L,R(2,5))+Y.subs(L,R(2,5)),R(211400,29))

    data = {
        "problem_id": "optimal-control-reach-eco-evolutionary-nalpone0243386",
        "source_sha256": "f798f591a6b89181fa3cec87be2c3c6f580832f066ea962fb119cbe22fa73d78",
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
