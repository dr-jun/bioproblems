#!/usr/bin/env python3
"""Exact symbolic checks for PMC4080254.1, Eq. (1), steady states before (3)."""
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

    # Constructed Eq. (1) specialization. k2* = 0, remaining unlisted coefficients one.
    x, y, z = sp.symbols("x y z", real=True)
    rates = [ (4*x+8*y)/(1+x+y+z+x*z)-x,
              6*y/(1+x+y+z+y*z)-y, 5*z/(1+2*x+y+z+x*z+y*z)-z ]
    points = {(0,0,0), (3,0,0), (0,0,4), (1,0,1), (4,1,0)}
    for pt in sorted(points):
        sub = dict(zip((x, y, z), pt))
        for j, f in enumerate(rates, 1):
            check(f"component {j} at {pt}", f.subs(sub), 0)
    # If y and z are both positive the two per-capita balances would give
    # 0 = 1+x+x*z. Otherwise solve the two coordinate faces exactly.
    py = sp.together(rates[1]).as_numer_denom()[0]
    pz = sp.together(rates[2]).as_numer_denom()[0]
    check("incompatible interior balances", py/y-pz/z, 1+x+x*z)
    polys = [sp.together(f).as_numer_denom()[0] for f in rates]
    xz = sp.solve_poly_system([polys[i].subs(y, 0) for i in (0, 2)], x, z, strict=True)
    xy = sp.solve_poly_system([polys[i].subs(z, 0) for i in (0, 1)], x, y, strict=True)
    valid = {(a,0,b) for a,b in xz} | {(a,b,0) for a,b in xy}
    check("symmetric difference from predicted list", len(valid ^ points), 0)
    check("nonnegative equilibrium count", len(valid), 5)

    # More restrictive example. The axial levels are 10, and (6)-(8) hold.
    r = [(44*x+3*y)/(1+x+3*y+6*z+3*x*z)-4*x, 6*y/(1+x+y+z+3*y*z)-y,
         11*z/(1+6*x+y+z+3*x*z+3*y*z)-z]
    margins = [44-4,6-1,11-1,1+10-6,1+60-11,4*(1+60)-44,1+10-6]
    check("minimum strict margin in (6)-(8)", min(margins), 5)
    faces = [(0,0,0),(10,0,0),(0,0,10),(1,0,1),(1,4,0),(sp.Rational(15,8),sp.Rational(25,8),0)]
    check("distinct boundary points", len(set(faces)), 6)
    for pt in faces:
        sub = dict(zip((x, y, z), pt))
        check(f"squared residual at {pt}", sum(f.subs(sub)**2 for f in r), 0)
    xx = 5/(5+3*z)
    yy = (5-z-xx)/(1+3*z)
    qz = 369*z**2 + 345*z - 710
    check("interior elimination", (44*x+3*y-4*x*(1+x+3*y+6*z+3*x*z)).subs({x:xx,y:yy}),
          -3*z*qz/((3*z+1)*(3*z+5)**2))
    check("positive root in (1/2,1)", sp.Poly(qz,z).count_roots(sp.S.Half,1), 1)
    for j in (1, 2):
        check(f"remaining interior equation {j+1}", r[j].subs({x:xx,y:yy}), 0)

    payload = {
        "problem_id": "mathematical-modeling-gata-switching-6175205098s1s8",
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
