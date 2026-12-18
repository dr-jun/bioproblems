#!/usr/bin/env python3
"""PMC7010286.1, (1) and (2). Distinguish an amount per volume from exposure."""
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

    t,T,A,B,a,b,m = sp.symbols("t T A B a b m", positive=True)
    share = 100*A/(A+B)
    check("scale invariance", share.subs({A:m*A,B:m*B}), share)
    check("share derivative", a*share.diff(A)+b*share.diff(B), 100*(a*B-b*A)/(A+B)**2)
    check("finite increment", share.subs({A:A+a,B:B+b})-share,
          100*(a*B-b*A)/((A+B)*(A+B+a+b)))
    check("sample 1:3", share.subs({A:1,B:3}), 25)
    # Unit gamma parameters, amplitude and clearance.
    u = sp.exp(-t)/sp.gamma(1)
    x = t*sp.exp(-t)
    check("transient ODE", x.diff(t)-u+x, 0)
    check("initial transient", x.subs(t,0), 0)
    release = sp.integrate(u,(t,0,T))
    auc = sp.integrate(x,(t,0,T))
    check("accumulated source", release, 1-sp.exp(-T))
    check("concentration AUC", auc, 1-(1+T)*sp.exp(-T))
    check("balance", release-auc, x.subs(t,T))
    check("gap at T=1", (release-auc).subs(T,1), sp.exp(-1))
    check("recipient residual", sp.diff(sp.exp(-m*t),t)+m*sp.exp(-m*t), 0)

    payload = {
        "problem_id": "mathematical-model-dynamics-soluble-nalpone0228508",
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
