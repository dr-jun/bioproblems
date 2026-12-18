#!/usr/bin/env python3
"""PMC8445918.1, Mathematical simulation and Sensitivity analysis."""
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
    s = sp.symbols("s0:3")
    e = sp.symbols("e0:3", nonnegative=True)
    w = sp.symbols("w0:3")
    c = sp.Symbol("c", real=True)
    d = [v+R(1,10) for v in e]
    h = [(v-u)/k for v,u,k in zip(s,e,d)]
    b = [v*k for v,k in zip(w,d)]
    score = sum(v**2 for v in h)
    err = sum(k*(v-u) for k,v,u in zip(w,s,e))
    norm = sum(v**2 for v in b)
    check("near-zero observation example, two points", 2*(R(1,100)/R(1,10))**2, R(1,50))
    check("linear statistic", sum(u*v for u,v in zip(h,b)), err)
    # Lagrange identity before substituting the standardized residuals.
    r = sp.symbols("r0:3")
    gram = sum(v**2 for v in r)*norm-sum(u*v for u,v in zip(r,b))**2
    slack = sum((r[i]*b[j]-r[j]*b[i])**2 for i in range(3) for j in range(i))
    check("three-point sum of squares", sp.expand(gram-slack), 0)
    fit = dict(zip(s,e))
    check("exact fit", score.subs(fit), 0)
    sharp = {v:u+c*k*l**2 for v,u,k,l in zip(s,e,w,d)}
    check("extremal residual norm", score.subs(sharp), c**2*norm)
    check("attainment", err.subs(sharp), c*norm)
    v, z = sp.symbols("v z", positive=True)
    Q = sp.Function("Q")
    check("log slope", sp.diff(sp.log(Q(sp.exp(z))), z).subs(z,sp.log(v)),
          v*Q(v).diff(v)/Q(v))
    # Constructed weekly totals with constant ratio v².
    totals = [v**(2*i) for i in range(8)]
    q = sum(totals[t-3]/totals[t-4] for t in range(4,11))/7
    check("mean of W4 to W10 ratios", q, v**2)
    check("elasticity", v*q.diff(v)/q, 2)
    check("one-percent relative quotient bias", 100*(q.subs(v,101*v/100)/q-1)-2, R(1,100))

    payload = {
        "problem_id": "combination-approach-pseudotime-mathem-4159802197887z",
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
