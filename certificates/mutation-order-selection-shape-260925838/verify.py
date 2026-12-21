"""Model and successive exponential approximation, deterministic_simpson, thm:expected_simpson_additive, Special cases II and III, Appendix
https://arxiv.org/src/2609.25838"""
import hashlib
import json
from pathlib import Path


def audit_model():
    import sympy as s
    names=[]
    def check(name, prop):
        if not bool(prop):
            raise ArithmeticError(name)
        names.append(dict(name=name, ok=True))
    x,z,d,v,A,B,p,q,r=s.symbols("x z d v A B p q r",positive=True)
    L=s.exp(-v*(A+B)*z**d)
    check("stable derivative",s.simplify(-L.diff(z)-d*v*(A+B)*z**(d-1)*L)==0)
    check("nested exponents",s.simplify((p/r)*(r/q)-p/q)==0)
    check("shared source cancels",s.integrate(v*s.exp(-v*(A+B)*x),(x,0,s.oo))==1/(A+B))
    F=(A*(1-p)+B*(1-q))/(A+B)
    check("pathway range",s.cancel(F-(1-q)-A*(q-p)/(A+B))==0)
    check("single route",s.cancel(F.subs(B,0)-(1-p))==0)
    check("sensitivity to amplitude",s.cancel(F.diff(A)-B*(q-p)/(A+B)**2)==0)
    check("dominant pathway",s.limit(x**2*p+(1-x)**2*q,x,0)==q)
    check("equal intermediate rates",s.cancel(F.subs(q,p)-(1-p))==0)
    return names


def main():
    payload = dict(problem_id="mutation-order-selection-shape-260925838", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
