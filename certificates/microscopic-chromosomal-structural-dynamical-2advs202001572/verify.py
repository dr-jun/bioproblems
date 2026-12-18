#!/usr/bin/env python3
"""Chu and Wang, PMC7578896, Eqs. 1–2. One binary contact, thermal units.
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
    A, B, w, v, f = sp.symbols("A B w v f", positive=True)
    u = sp.symbols("u", real=True)
    # w=exp(-u). Group all microstates by their binary contact indicator.
    m = sp.symbols("m0:5", positive=True)
    I = (0, 1, 0, 0, 1)
    Z = sum(a*w**b for a, b in zip(m, I))
    M = sum(b*a*w**b for a, b in zip(m, I))
    base = {A: m[0]+m[2]+m[3], B: m[1]+m[4]}
    p = B*w/(A+B*w)
    check("five-state partition", Z, (A+B*w).subs(base))
    check("first moment over partition", M/Z, p.subs(base))
    check("odds ratio", p/(1-p), B*w/A)
    check("reweighting increment", p.subs(w, v)-p, A*B*(v-w)/((A+B*w)*(A+B*v)))
    check("exact inverse fugacity for interior f", p.subs(w, A*f/(B*(1-f))), f)
    check("fit sensitivity", sp.diff(-sp.log(A*f/(B*(1-f))), f), -1/(f*(1-f)))
    q = p.subs(w, sp.exp(-u))
    objective = sp.log(A+B*sp.exp(-u)) + u*f
    check("dual score", objective.diff(u), f-q)
    check("dual curvature", objective.diff(u, 2), q*(1-q))
    check("response", q.diff(u), -q*(1-q))
    check("structural contact", q.subs(A, 0), 1)
    check("forbidden contact", q.subs(B, 0), 0)
    check("zero field", q.subs({A: 3, B: 2, u: 0}), R(2, 5))
    check("log two tilt", q.subs({A: 3, B: 2, u: sp.log(2)}), R(1, 4))

    payload = {
        "problem_id": "microscopic-chromosomal-structural-dynamical-2advs202001572",
        "source_sha256": "8c689c02307ab899105648ff05ea83e18a712131aee57da4bdd8192991a32a83",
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
