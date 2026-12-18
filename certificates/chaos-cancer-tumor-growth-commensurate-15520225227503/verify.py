#!/usr/bin/env python3
"""PMC9142312.1, §2, (1), (2), (6) and Fig. 2. Exact root and sign isolation."""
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

    R = sp.Rational
    x, y, z, w = sp.symbols("x y z w")
    a,b,c = [R(k,10000) for k in (7455,7367,5619)]

    def factor(k,u,v,r):
        return k*(1-v)*(1+r)-u*v

    g = sp.Matrix([factor(a,x,y,z),factor(b,y,z,x),factor(c,z,x,y)])
    F = sp.diag(x,y,z)*g
    J = F.jacobian([x,y,z])
    check("diagonal trace identity", J.trace()-sum(g), -x*y-y*z-z*x)
    p = sp.Symbol("p")
    check("E3 guard at a=1", -factor(1,-1,y,0), -1)
    check("E3 corrected for a != 1", factor(p,-1,p/(p-1),0), 0)
    for i, point in enumerate([(0,0,0),(0,-1,b/(b-1)),(c/(c-1),0,-1),(-1,a/(a-1),0)]):
        res = F.subs(dict(zip((x,y,z),point)))
        check(f"E{i} sum of squared residuals", res.dot(res), 0)
    # Leading monomials x, y², yz, z⁸ leave 1,y,z,...,z⁷. Thus at most
    # nine distinct complex affine zeros even before dividing out x,y,z.
    G = sp.groebner(F,x,y,z,domain=sp.QQ)
    lm = [f.monoms()[0] for f in G.polys]
    check("full ideal leading monomials", int(lm == [(1,0,0),(0,2,0),(0,1,1),(0,0,8)]), 1)
    H = sp.groebner(g,x,y,z,domain=sp.QQ)
    X,Y,P = x-H[0],y-H[1],sp.Poly(H[-1],z)
    check("triangular lift", int((X.free_symbols | Y.free_symbols)=={z}), 1)
    check("quintic degree", P.degree(), 5)
    check("full eliminant", G[-1], z*(z+1)*(z-b/(b-1))*P.as_expr())
    for j, f in enumerate(g):
        check(f"lift component {j+1}", sp.rem(f.subs({x:X,y:Y}),P.as_expr(),z), 0)
    roots = P.intervals(eps=R(1,10**20))
    check("simple real z roots", sum(int(m==1) for _,m in roots), 5)

    def box(f, interval):
        # Exact rational Horner enclosure, reduced modulo P at its roots.
        lo, hi = interval
        u = v = 0
        for coeff in sp.Poly(f,z,domain=sp.QQ).rem(P).all_coeffs():
            products = [lo*u,lo*v,hi*u,hi*v]
            u, v = min(products)+coeff, max(products)+coeff
        return u,v

    def sign(bounds):
        lo, hi = bounds
        if lo > 0:
            return 1
        if hi < 0:
            return -1
        raise ValueError(f"unresolved sign {bounds}")

    for i,((lo,hi),_) in enumerate(roots):
        boxes = [box(f,(lo,hi)) for f in (X,Y,z)]
        signs = tuple(map(sign,boxes))
        expected = [(-1,1,-1),(1,-1,-1),(-1,-1,-1),(-1,-1,1),(1,1,1)][i]
        check(f"root {i+1} xyz signs {expected}", int(signs==expected), 1)
        if i == 4:
            for symbol,(l,r),mid in zip("xyz",boxes,(5961,6718,6364)):
                check(f"positive {symbol} rounds to {mid}/10000", int(bool(R(2*mid-1,20000)<l<=r<R(2*mid+1,20000))), 1)

    # At the unique positive root, discriminate the cubic itself, avoiding
    # floating-point eigenvalues at rounded (non-equilibrium) coordinates.
    interval = roots[-1][0]
    poly = J.charpoly(w).as_expr()
    def eigbox(f):
        return box(f.subs({x:X,y:Y}),interval)

    check("one real eigenvalue and a nonreal pair", sign(eigbox(sp.discriminant(poly,w))), -1)
    for point, sg in [(R(-134978,100000),-1),(R(-134977,100000),1)]:
        check(f"characteristic sign at {point}", sign(eigbox(poly.subs(w,point))), sg)
    tlo,thi = eigbox(J.trace())
    check("conjugate real part rounds to 0.0712",
          int(bool(R(7115,100000) < (tlo+R(134977,100000))/2 <= (thi+R(134978,100000))/2 < R(7125,100000))), 1)
    rounded = {x:R(5961,10000),y:R(6718,10000),z:R(6364,10000)}
    check("rounded coordinates are not exact", F[0].subs(rounded), R(-11462877819,250000000000000))

    payload = {
        "problem_id": "chaos-cancer-tumor-growth-commensurate-15520225227503",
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
