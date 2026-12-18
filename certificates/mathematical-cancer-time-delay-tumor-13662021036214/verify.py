#!/usr/bin/env python3
"""Exact symbolic checks for PMC8546790.1, (2.2), Theorem 3.1, (3.3)–(3.5), (4.1)."""
import hashlib
import json
from pathlib import Path

import sympy as sp


def main() -> None:
    checks = []

    def check(name, actual, expected):
        if sp.simplify(actual - expected) != 0:
            raise ValueError(f"{name}: {actual} != {expected}")
        checks.append({"name": name, "expected": str(expected), "ok": True})

    t, a, b, c, d, P, z0 = sp.symbols("t a b c d P z0", positive=True)
    x, y, z, Y, Z, l, E = sp.symbols("x y z Y Z l E")
    F = sp.Matrix([-x+Y*Z/(1+Z), a*x-b*y+c, d*z-Y*Z])
    path = 1-sp.Rational(3, 4)*sp.exp(t)
    sub = {a:2, b:2, c:1, d:1, x:sp.S.Half, y:1, z:path, Y:1, Z:1}
    for i, r in enumerate(F.subs(sub)-sp.Matrix([0, 0, path.diff(t)])):
        check(f"first step component {i+1}", r, 0)
    check("initial tumor", path.subs(t, 0), sp.Rational(1, 4))
    check("upper bound at half via exp(t) > 1+t", path.subs(sp.exp(t), 1+t).subs(t, sp.S.Half),
          -sp.Rational(1, 8))
    step = P/d + (z0-P/d)*sp.exp(d*t)
    check("constant delayed product", step.diff(t)-d*step+P, 0)
    check("nonnegativity threshold", step*sp.exp(-d*t), z0-P/d*(1-sp.exp(-d*t)))
    steady = F.subs({Y:y, Z:z})
    check("origin residual y", steady[1].subs({x:0,y:0}), c)
    for tag, pt in [("tumor-free", (0,c/b,0)), ("coexistence", ((b*d-c)/a,d,(b*d-c)/(c+(a-b)*d)))]:
        for i, r in enumerate(steady.subs(dict(zip((x,y,z),pt)))):
            check(f"{tag} residual {i+1}", r, 0)
    # Differentiate current variables and delayed variables independently.
    J = (F.jacobian([x,y,z]) + E*sp.zeros(3,1).row_join(F.jacobian([Y,Z]))).subs({Y:y,Z:z})
    det = (l*sp.eye(3)-J).det()
    cubic = l**3+(1+b-d)*l**2+(b-d-b*d)*l-b*d
    printed = cubic + E*(y*l**2+(b*y+y-a*z/(1+z))*l+a*d*z/(1+z)+b*y)
    check("determinant minus (3.4)", det-printed, -a*y*z**2*E**2/(1+z)**2)
    check("coexistence at zero frequency", det.subs({a:2,b:2,d:1,y:1,z:1,E:1,l:0}), sp.S.Half)
    check("tumor-free characteristic factor", det.subs(z,0), (l+1)*(l+b)*(l-d+y*E))
    check("listed eigenvalue at delay one", det.subs({b:1,d:1,y:3,z:0,l:-2,E:sp.exp(2)}),
          3*(sp.exp(2)-1))
    check("cubic derivative minus (4.1) cubic part", cubic.diff(l)-(3*l**2+2*(1+b-d)*l+b-b*d-b), b-d)

    payload = {
        "problem_id": "mathematical-cancer-time-delay-tumor-13662021036214",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": checks,
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(
        json.dumps(payload, indent=2) + "\n", encoding="utf-8"
    )
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
