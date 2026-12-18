#!/usr/bin/env python3
"""Offline checks for 10.1158/0008-5472.CAN-16-2871.
Source snapshot https://pmc-oa-opendata.s3.amazonaws.com/PMC5553595.1/PMC5553595.1.xml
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

    s, q, a, b, t, k, l = sp.symbols("s q a b t k l", real=True)
    def alpha(v):
        return 1+s*v/(1+v)

    check("lower offset", alpha(q)-1, s*q/(1+q))
    check("upper offset", 1+s-alpha(q), s/(1+q))
    check("antagonist", alpha(1).subs(s, -R(1,2)), R(3,4))
    check("strict upper fails by", (alpha(1)-1-s).subs(s,-R(1,2)), R(1,4))
    check("additive endpoint", alpha(q).subs(s,0), 1)
    check("saturation", sp.limit(alpha(q), q, sp.oo), 1+s)
    check("unique inverse away from s=0", sp.cancel((alpha(q)-1)/(1+s-alpha(q))), q)
    check("sensitivity", sp.diff(alpha(q),q), s/(1+q)**2)
    check("fixed sum", alpha((a+b)**2/4)-alpha(a*b),
          s*(a-b)**2/((4+(a+b)**2)*(1+a*b)))
    check("curvature at equal split", sp.diff(alpha(a*(t-a)),a,2).subs(a,t/2),
          -2*s/(1+t**2/4)**2)
    v = a*b*sp.exp(-(k+l)*t)
    check("FD3 clearance with FD4", sp.diff(alpha(v),t), -(k+l)*s*v/(1+v)**2)
    check("equal partition numerical", alpha(R(4)).subs(s,R(1,2)), R(7,5))

    data = {
        "problem_id": "pharmacokinetics-drug-interactions-det-85472can162871",
        "source_sha256": "3a20a92c11e432abe843fb7368501e4b6d71da0018b383ec217acb208de0e136",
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
