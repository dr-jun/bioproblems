#!/usr/bin/env python3
"""Andrecut, arXiv:1304.2054, direct method and two-dimensional model.
Run offline with SymPy. The source hash identifies the raw archive or JATS XML.
"""
import hashlib
import json
from pathlib import Path

import sympy as sp


def main():
    checks = []

    def check(name, actual, expected):
        residual = sp.simplify(actual - expected)
        zero = sp.zeros(*residual.shape) if isinstance(residual, sp.MatrixBase) else 0
        if residual != zero:
            raise ArithmeticError(f"{name}: {actual} != {expected}")
        checks.append({"name": name, "expected": str(expected), "ok": True})

    R = sp.Rational
    x, y, c, u, v, g, kp, km, A, t, l = sp.symbols("x y c u v g kp km A t l", positive=True)
    check("association multiplier", km*(kp/km*A*x), kp*A*x)
    check("literal ratio excess at kp=2, km=1", (km*(km/kp)-kp).subs({kp:2,km:1}), -R(3,2))
    check("waiting time normalization", sp.integrate(kp*sp.exp(-kp*t),(t,0,sp.oo)), 1)
    check("density at zero for rate two", (kp*sp.exp(-kp*t)).subs({kp:2,t:0}), 2)
    F = c*x*(g/(u*x+v*y+1)-1)
    G = F.xreplace({x:y,y:x})
    J = sp.Matrix([F,G]).jacobian([x,y])
    common = -c*(g-1)/g
    contrast = common*(u-v)/(u+v)
    invasion = -c*(g-1)*(v-u)/(u+v*(g-1))
    m = (g-1)/(u+v)
    r = (g-1)/u
    for name, point, eig in [
        ("balanced", {x:m,y:m}, contrast),
        ("first exclusive", {x:r,y:0}, invasion),
        ("second exclusive", {x:0,y:r}, invasion),
    ]:
        check(name+" equilibrium", sp.Matrix([F,G]).subs(point), sp.zeros(2,1))
        check(name+" characteristic polynomial", (l*sp.eye(2)-J.subs(point)).det(), (l-common)*(l-eig))
    line = {v:u, y:r-x}
    check("critical continuum", sp.Matrix([F,G]).subs(line), sp.zeros(2,1))
    check("critical trace", J.subs(line).trace(), common)
    check("critical tangent", J.subs(line)*sp.Matrix([1,-1]), sp.zeros(2,1))
    check("missing scale", common.subs({c:2,g:4}), -R(3,2))
    for U,V,odd,inv in [(1,2,R(1,2),-R(6,7)),(2,1,-R(1,2),R(6,5))]:
        w = {u:U,v:V,g:4,c:2}
        check(f"contrast at {U}/{V}", contrast.subs(w), odd)
        check(f"invasion at {U}/{V}", invasion.subs(w), inv)

    payload = {
        "problem_id": "monte-carlo-simulation-multi-dimensional-13042054",
        "source_sha256": "e1130d5fdb1ef276ef888a5bfca0d12f066554a583139af0e7abc78fe6e545aa",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": checks,
    }
    raw = json.dumps(payload, sort_keys=True, indent=2).encode()
    payload["sha256"] = hashlib.sha256(raw).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(
        json.dumps(payload, indent=2) + "\n", encoding="utf-8"
    )
    print(f"OK {payload['problem_id']} {len(checks)} checks {payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
