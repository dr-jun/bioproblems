#!/usr/bin/env python3
"""Offline symbolic audit of PMC8419000 (DOI 10.1016/j.stem.2021.04.002).
XML snapshot: https://pmc-oa-opendata.s3.amazonaws.com/PMC8419000.1/PMC8419000.1.xml
Numbers used as test inputs are mathematical examples.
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
        if residual != 0:
            raise ArithmeticError(f"{name}: {residual}")
        checks.append({"name": name, "expected": str(expected), "ok": True})

    s,x,q,y = sp.symbols("s x q y", positive=True)
    # Uniform fraction. For γN(y)=y² on (0,1], x/q ≤ 1 gives q ≥ x.
    inner = sp.integrate((x/q)**2,(q,x,1))
    raw = sp.integrate(inner,(x,s,1))
    gain = sp.integrate(2*y**2/y,(y,s,1))
    net = gain-s**2
    def moment(v,k):
        return sp.integrate(s**k*v,(s,0,1))

    check("inner integral", inner, x-x**2)
    check("displayed FD5", raw, R(1,6)-s**2/2+s**3/3)
    check("uniform binary gain", gain,1-s**2)
    check("gain minus parent", net,1-2*s**2)
    check("displayed at half", raw.subs(s,R(1,2)), R(1,12))
    check("corrected at half", net.subs(s,R(1,2)), R(1,2))
    check("displayed count",moment(raw,0),R(1,12))
    check("displayed size",moment(raw,1),R(1,40))
    check("two gains per event",moment(gain,0),2*moment(s**2,0))
    check("one net count per event",moment(net,0),R(1,3))
    check("total size conserved",moment(net,1),0)
    check("second moment",moment(net,2),-R(1,15))
    for k in range(4):
        weak = sp.integrate(y**2*sp.integrate((q*y)**k+((1-q)*y)**k-y**k,(q,0,1)),(y,0,1))
        check(f"weak form at degree {k}", weak,moment(net,k))

    data = {
        "problem_id": "inflation-collapse-dynamics-drive-jstem202104002",
        "source_sha256": "1cc018c8991b95bad86e0e770d8a00f9e1a4ed49bdb73020ad6f9053a3ece4a8",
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
