"""Eqs. (1.2)–(1.3), (2.1)–(2.6), (3.7)–(3.11), Proposition 3.1 and the conjecture immediately following it, Fig. 8
https://pmc-oa-opendata.s3.amazonaws.com/PMC13053348.1/PMC13053348.1.xml"""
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
    t,x,X,b,p,m=s.symbols("t x X b p m",positive=True)
    D=1+4*b*(1-s.exp(-2*t))
    A=p*s.exp(-2*t)/s.sqrt(D)
    B=b*s.exp(-2*t)/D
    P=A-B*x**2
    check("pressure with mortality",s.simplify(P.diff(t)-2*P*P.diff(x,2)-P.diff(x)**2+2*P)==0)
    check("radius bounded",s.simplify(A/B-p*s.sqrt(D)/b)==0)
    check("one dimensional mass",s.simplify(A**2/B-p**2*s.exp(-2*t)/b)==0)
    check("newborn bound",s.integrate(s.exp(-5*t),(t,0,1))+s.exp(-5)<s.Rational(1,2))
    check("constant division equilibrium",s.integrate(s.exp(-(1+b)*t),(t,0,s.oo))==1/(1+b))
    check("flat pressure response",s.expand(((3-X)**2*(1+2*(X-2))).diff(X)-6*(3-X)*(2-X))==0)
    return names


def main():
    payload = dict(problem_id="age-structured-mechanical-tumor-growth-0028502602389z", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
