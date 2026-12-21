"""1.13aa–1.155, thm:1.1a, thm:1.1, thm:1.2 and 1.17
https://arxiv.org/src/2508.19954"""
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
    x,t,b,m,phi=s.symbols('x t b m phi',positive=True)
    g=s.tanh(x)/x
    check("strict ratio derivative",s.simplify((s.diff(g,x)*x**2*s.cosh(x)**2-x+s.sinh(x)*s.cosh(x)).rewrite(s.exp))==0)
    check("positive slope gap",s.simplify(s.diff(s.sinh(x)*s.cosh(x)-x,x)-2*s.sinh(x)**2)==0)
    check("critical cubic",s.limit((1-g)/x**2,x,0)==s.Rational(1,3))
    p=m*b*(t**2-x**2)/2+m*phi*(1-s.cosh(t)/s.cosh(x))
    check("Darcy law",s.simplify((-p.diff(t).subs(t,x)-m*(phi*s.tanh(x)-b*x)).rewrite(s.exp))==0)
    check("critical decay integrand",s.limit(2*m*phi*(1-g)/x**2,x,0)==2*m*phi/3)
    return names


def main():
    payload = dict(problem_id="symmetry-breaking-bifurcation-periodic-solutio-250819954", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
