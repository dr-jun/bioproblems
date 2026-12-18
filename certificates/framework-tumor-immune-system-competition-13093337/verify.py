#!/usr/bin/env python3
"""Exact symbolic checks for arXiv:1309.3337, ncC, ncI, charpol, lascond and dulacth."""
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

    x, y, alpha, sigma, l = sp.symbols("x y alpha sigma l", positive=True)
    f, phi, q, psi = (sp.Function(t)(x) for t in ["f","phi","q","psi"])
    F = x*(alpha*f-phi*y)
    G = sigma*q-psi*y
    C = alpha*f/phi
    B = 1/(x*y*phi)
    D = sp.diff(B*F,x) + sp.diff(B*G,y)
    check("weighted divergence", D, C.diff(x)/y-sigma*q/(x*phi*y**2))
    check("printed minus actual", alpha*C.diff(x)/y-sigma*q/(x*phi*y**2)-D,
          (alpha-1)*C.diff(x)/y)
    # phi=q=sigma=y=1, f=1-x/2, alpha=2.
    example = D.subs({alpha:2, f:1-x/2, phi:1, q:1, sigma:1, y:1}).doit().subs(x,1)
    check("logistic example", example, -2)
    check("flat, zero influx", D.subs({f:1, phi:1, q:0}).doit(), 0)
    a, p, c, i = sp.symbols("a p c i")
    C0, I0 = sp.Function("C")(x), sp.Function("I")(x)
    J = sp.Matrix([x*phi*(C0-y), psi*(I0-y)]).jacobian([x,y])
    J = J.subs({C0.diff(x):c, I0.diff(x):i}).subs({C0:y,I0:y,psi:p}).subs(x*phi,a)
    check("nullcline characteristic polynomial", (l*sp.eye(2)-J).det(),
          l**2+(p-a*c)*l+p*a*(i-c))

    payload = {
        "problem_id": "framework-tumor-immune-system-competition-13093337",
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
