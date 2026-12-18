#!/usr/bin/env python3
"""Exact symbolic checks for arXiv:0904.2494, system1–2, eq0–1 and proof of lemma2."""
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

    s = sp.Symbol("s", real=True)
    x, w, tau = sp.symbols("x omega tau", positive=True)
    b = sp.Symbol("b", negative=True)
    # Differentiate the characteristic integral in lambda and set lambda=i*omega.
    R = 1-2*b/tau*sp.integrate(s*sp.cos(w*s), (s, -tau, 0))
    I = -2*b/tau*sp.integrate(s*sp.sin(w*s), (s, -tau, 0))
    r = 1+2*b*tau*(x*sp.sin(x)+sp.cos(x)-1)/x**2
    j = 2*b*tau*(x*sp.cos(x)-sp.sin(x))/x**2
    check("integrated real part", R.subs(w,x/tau), r)
    check("integrated imaginary part", I.subs(w,x/tau), j)
    cross = {b: x**2/(2*tau*(sp.cos(x)-1))}
    rc = 2-x*sp.sin(x)/(1-sp.cos(x))
    check("corrected real part", r.subs(cross), rc)
    check("imaginary part", j.subs(cross), (sp.sin(x)-x*sp.cos(x))/(1-sp.cos(x)))
    check("gap times positive denominator", (rc-1+sp.cos(x))*(1-sp.cos(x)),
          sp.sin(x)*(sp.sin(x)-x))
    phase = 5*sp.pi/6
    b0 = cross[b].subs({x:phase, tau:1})
    delta = b0*(1/phase-1)
    check("real root condition", delta+b0-2*b0*sp.sin(phase)/phase, 0)
    check("imaginary root condition", phase+2*b0*(1-sp.cos(phase))/phase, 0)
    check("sinc above later positive lobes", sp.sin(phase)/phase-1/(2*sp.pi), 1/(10*sp.pi))
    check("phase witness", rc.subs(x,phase), 2-phase/(2+sp.sqrt(3)))

    payload = {
        "problem_id": "stability-limit-cycles-pluripotent-stem-09042494",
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
