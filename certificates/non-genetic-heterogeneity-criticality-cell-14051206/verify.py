#!/usr/bin/env python3
"""Pal, Ghosh and Bose, arXiv:1405.1206, Eqs. 1–2, Table 1 case 2(i).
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
    a, x, y = sp.symbols("a x y", positive=True)
    f = a*x/(2+x)+4/(2+y)-x-x*y/2
    g = f.xreplace({x: y, y: x})
    J = sp.Matrix([f, g]).jacobian([x, y])
    P = (x+2)*(y+2)
    gap = P-2*(a+2)
    check("symmetry factor", (f-g)*P, -(x-y)*gap)
    check("remaining equation", f*P+x*(y+2)*gap/2, 8-2*x*y)
    check("off-diagonal discriminant", (a-2)**2-16, (a-6)*(a+2))
    diag_a = (x+2)**2/2-4/x
    diag = {a: diag_a, y: x}
    check("symmetric branch", f.subs(diag), 0)
    check("branch monotonicity", diag_a.diff(x), (x**3+2*x**2+4)/x**2)
    check("parameter displacement", diag_a-6, (x-2)*(x**2+6*x+4)/(2*x))
    check("symmetric mode", (J[0,0]+J[0,1]).subs(diag), -(x**3+2*x**2+4)/(x*(x+2)))
    check("antisymmetric mode", (J[0,0]-J[0,1]).subs(diag), 4*(x-2)/(x*(x+2)**2))
    check("critical determinant", J.det().subs({a: 6, x: 2, y: 2}), 0)
    check("5.99 below onset", (a-6).subs(a, R(599,100)), -R(1,100))
    branch = {a: x+4/x+2, y: 4/x}
    check("first asymmetric balance", f.subs(branch), 0)
    check("second asymmetric balance", g.subs(branch), 0)
    check("asymmetric determinant", J.det().subs(branch), (x-2)**2/(x+2)**2)
    check("asymmetric trace", J.trace().subs(branch), -(3*x**2+8*x+12)/(x+2)**2)
    S = sp.Matrix([[1,-1,-1,0,0],[0,0,-1,1,-1]])
    flux = sp.Matrix([a*x/(2+x)+4/(2+y), x, x*y/2, a*y/(2+y)+4/(2+x), y])
    check("reaction balances", S*flux, sp.Matrix([f, g]))
    q = flux.subs({a: 6, x: 2, y: 2})
    check("nonzero reaction flux", q, sp.Matrix([4,2,2,4,2]))
    check("zero net flux", S*q, sp.zeros(2,1))

    payload = {
        "problem_id": "non-genetic-heterogeneity-criticality-cell-14051206",
        "source_sha256": "6473066e3b270c203cb39e8af5c1ddb95a9ea117bfa2433b51d0ee39e7ec6886",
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
