#!/usr/bin/env python3
"""arXiv:math/0610656, (7)–(12) and Proposition 1(iii), discrete delays."""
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
    a,d,b,c,B,f,x,y,s,t,r = sp.symbols("a1 a2 b1 b2 b3 b4 x0 y0 s t r", positive=True)
    u,w = sp.symbols("u w",real=True)
    z = sp.Symbol("z")
    A,q,C = a*b*x,b*x,d*c*x
    E = sp.exp
    M = sp.Matrix([[z,d*x],[c-b*y*E(-z*s),z+B-b*x*E(-z*t)]])
    D = z**2+B*z-C+A*E(-z*s)-q*z*E(-z*t)
    check("determinant from linearization", M.det().subs(y,a/d), D)
    check("no delays", D.subs({s:0,t:0}), z**2+(B-q)*z+A-C)
    complex_value = sp.expand_complex(D.subs(z,u+sp.I*w))
    check("imaginary part", sp.im(complex_value),
          (2*u+B)*w-A*E(-u*s)*sp.sin(w*s)-q*E(-u*t)*(w*sp.cos(w*t)-u*sp.sin(w*t)))
    check("real axis lower envelope", u**2+B*u-C+A*(1-u*s)-q*u,
          u**2+(B-q-A*s)*u+A-C)
    data = {a:R(11,3), d:1, b:3, c:10, B:4, f:R(41,3), x:1, y:R(11,3),
            s:sp.log(R(11,8)), t:0}
    check("first strict margin", (f/B-c/b).subs(data), R(1,12))
    check("second strict margin", (a/d-f/B).subs(data), R(1,4))
    check("x equilibrium", (a*x-d*x*y).subs(data), 0)
    check("y equilibrium", (b*x*y-c*x-B*y+f).subs(data), 0)
    check("upper bound minus log majorant", ((B+q)/A-(E(s)-1)).subs(data), R(23,88))
    check("positive root", D.subs(data).subs(z,1), 0)
    mode = M.subs(data).subs(z,1)*sp.Matrix([1,-1])
    check("mode residual norm squared",mode.dot(mode),0)
    check("delayed growing component", E(r-data[s]), 8*E(r)/11)
    check("safe corrected example margin", (B-q-A*s).subs({**data,s:R(1,22)}), R(1,2))

    payload = {
        "problem_id": "mathematical-approach-delay-kernel-role-math0610656",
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
