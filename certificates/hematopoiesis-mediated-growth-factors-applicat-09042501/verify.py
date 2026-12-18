#!/usr/bin/env python3
"""Offline checks for 10.1007/s11538-006-9121-9.
Source snapshot https://arxiv.org/src/0904.2501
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

    a,k,K,b,d,m,g,mu,G = sp.symbols("a k K b d m g mu G", positive=True)
    z,t = sp.symbols("z t",real=True)
    E = a/(k*(1+K*m**7))
    Q = mu*m/G
    beta = b*E/(1+E)
    H = a*b*z-d*(a+k)
    check("mature balance",G*Q,mu*m)
    check("factor balance",k*E,a/(1+K*m**7))
    check("resting balance reduction",sp.cancel((z*beta-d)*Q*(k*(1+K*m**7)+a)/Q),
          H-d*k*K*m**7)
    check("strict feedback",E.diff(m),-7*a*K*m**6/(k*(1+K*m**7)**2))
    M7 = H/(d*k*K)
    eqE = sp.cancel(E.subs(m**7,M7))
    check("factor branch",eqE,d/(b*z-d))
    check("resting branch",sp.cancel(z*b*eqE/(1+eqE)),d)
    alpha = 2*sp.exp(-g*t)-1
    T = sp.log(2*a*b/(d*(a+k)+a*b))/g
    check("delay boundary",sp.simplify(H.subs(z,alpha.subs(t,T))),0)
    check("factor at contact",eqE.subs(z,d*(a+k)/(a*b)),a/k)
    check("seventh power derivative",M7.subs(z,alpha).diff(t),-2*g*a*b*sp.exp(-g*t)/(d*k*K))
    check("no-delay test",M7.subs({d:1,a:2,k:1,K:1,b:2,z:1}),1)
    params = {mu:R(1,50),G:R(1,25),d:R(1,20),k:R(14,5),K:R(191,5000),
              b:R(1,2),a:6570,g:R(1,5)}
    ratio = sp.cancel((2*a*b/(d*(a+k)+a*b)).subs(params))
    # Bound log using 2 atanh(u), with the geometric remainder upper bound.
    u = (ratio-1)/(ratio+1)
    lo = 10*sum(u**(2*i+1)/(2*i+1) for i in range(12))
    hi = lo+10*u**25/(25*(1-u**2))
    check("atanh argument in (0,1)",sp.sign(u*(1-u)),1)
    check("threshold lower bound",sp.sign(lo-R(298,100)),1)
    check("threshold upper bound",sp.sign(3-hi),1)

    data = {
        "problem_id": "hematopoiesis-mediated-growth-factors-applicat-09042501",
        "source_sha256": "0316074bc784056133d53d4b0a2c5fe38e5012f822d24554014c892f04718287",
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
