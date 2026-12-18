#!/usr/bin/env python3
"""PMC10834764.1, (1)–(4), Hamiltonian at fixed state and costate."""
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

    x,y,z,u,v,U,V,t = sp.symbols("x y z u v U V t")
    xi,K,theta,alpha,a,b,g,d,k,n,s,h,m = sp.symbols("xi K theta alpha a b gamma delta kappa nu sigma psi mu")
    A,B,C,p,q,r = sp.symbols("A B C p q r")
    F = sp.Matrix([xi*x*(1-x/K)-theta*x*y-alpha*x*u,
                   a*(1-b*x)*y*z+g-d*y-k*y*u+n*y*v, s*x+h*x*u-m*z])
    H = A*u+B*v+C+sp.Matrix([p,q,r]).dot(F)
    su = A-p*alpha*x-q*k*y+r*h*x
    sv = B+q*n*y
    check("first switching coefficient", H.diff(u), su)
    check("second switching coefficient", H.diff(v), sv)
    check("affine decomposition", H-H.subs({u:0,v:0}), su*u+sv*v)
    check("comparison", H.subs({u:U,v:V})-H, su*(U-u)+sv*(V-v))
    check("Jensen equality", H.subs({u:t*u+(1-t)*U,v:t*v+(1-t)*V}),
          t*H+(1-t)*H.subs({u:U,v:V}))
    for var in [u,v]:
        for other in [u,v]:
            check(f"Hessian {var},{other}",H.diff(var,other),0)
    sample = dict.fromkeys(H.free_symbols-{u,v},sp.S.One)
    sample.update({K:2,p:3,q:-1})
    check("flat example first coefficient", su.subs(sample), 0)
    check("flat example second coefficient", sv.subs(sample), 0)
    check("constant value", H.subs(sample), -sp.S.Half)

    payload = {
        "problem_id": "optimal-dosage-protocols-mathematical-synerg-mmu20231303814",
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
