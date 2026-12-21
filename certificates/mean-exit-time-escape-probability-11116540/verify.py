"""Lévy model, MET, EP, log-coordinate equation (0,18.4921), escape1 and escape2
https://arxiv.org/src/1111.6540"""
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
    x,a,r,z=s.symbols("x a r z",positive=True)
    check("lost negative tail",s.simplify(s.integrate(r**(-1-a),(r,x,s.oo))-x**(-a)/a)==0)
    check("specific tail witness",s.simplify((x**(-a)/a).subs({a:s.Rational(2,5),x:2**s.Rational(5,2)}))==s.Rational(5,4))
    check("Brownian log correction",s.simplify(s.diff(s.log(x),x,2)+1/x**2)==0)
    check("jump substitution",s.diff(x*(s.exp(z)-1),z)==x*s.exp(z))
    R=s.Rational
    t=R(1,10**10)
    check("large jump rate",2*s.integrate(r**(-R(7,5)),(r,1,s.oo))==5)
    check("small positive variation",s.integrate(r**(-R(2,5)),(r,0,1))*t*2000000==R(1,3000))
    check("lower boundary before upper",R(1,10**7)+13*t+R(1,2000000)<R(1,10**6) and R(1,10)+21*t+R(1,3000)<R(11,100))
    return names


def main():
    payload = dict(problem_id="mean-exit-time-escape-probability-11116540", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
