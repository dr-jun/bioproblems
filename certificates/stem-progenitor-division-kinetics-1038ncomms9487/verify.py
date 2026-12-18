#!/usr/bin/env python3
"""Exact offline checks for PMC4632194 (10.1038/ncomms9487).
Calculation of cell division kinetics, displays FD1–FD2, Table 2.
The example inputs illustrate mathematical cases. No clinical estimation.
"""
import hashlib
import json
from pathlib import Path

import sympy as sp


def main():
    checks = []
    R = sp.Rational

    def check(name, value, expected):
        residual = sp.simplify(value - expected)
        if residual != 0:
            raise ArithmeticError(f"{name}: {residual}")
        checks.append({"name": name, "expected": str(expected), "ok": True})

    a, b, t, h = sp.symbols("a b t h", positive=True)
    p = b/(a+b)
    N = p*sp.exp(-a*t)+(1-p)*sp.exp(-b*t)
    pulse = 2*h*a*p
    swap = {a:b,b:a}
    s = -N.diff(t).subs(t,0)
    c = N.diff(t,2).subs(t,0)
    check("baseline",N.subs(t,0),1)
    check("balance",p*a,(1-p)*b)
    check("curve invariant",N.xreplace(swap),N)
    check("pulse invariant",pulse.xreplace(swap),pulse)
    check("proliferating share exchanged",p.xreplace(swap),1-p)
    check("first moment",s,2*a*b/(a+b))
    check("pulse redundancy",pulse,h*s)
    check("second moment",c,a*b)
    check("sum recovered",2*c/s,a+b)
    check("discriminant",(2*c/s)**2-4*c,(a-b)**2)
    check("division rate recovered with share",s/(2*p),a)
    check("loss rate recovered with share",s/(2*(1-p)),b)
    check("repeated root",N.subs(b,a),sp.exp(-a*t))
    check("two rates, illustrative pulse",pulse.subs({a:1,b:3,h:R(1,10)}),R(3,20))
    check("share difference", (p-p.xreplace(swap)).subs({a:1,b:3}),R(1,2))

    data = {
        "problem_id": "stem-progenitor-division-kinetics-1038ncomms9487",
        "source_sha256": {
            "https://pmc-oa-opendata.s3.amazonaws.com/PMC4632194.1/PMC4632194.1.xml": "dc7c0720292a42039ebc53bf9dd7a39d74b07de5625da8819c2928b0294b0550"
        },
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": checks,
    }
    data["sha256"] = hashlib.sha256(json.dumps(data, sort_keys=True, indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(
        json.dumps(data, indent=2) + "\n", encoding="utf-8"
    )
    print(f"OK {data['problem_id']} {len(checks)} checks {data['sha256'][:16]}")


if __name__ == "__main__":
    main()
