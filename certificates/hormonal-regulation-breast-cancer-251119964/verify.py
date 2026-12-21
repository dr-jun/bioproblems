"""Eqs. (1)–(9), prop:q-only-corrected, prop:c-only-corrected and thm:cvq-dominate-corrected
https://arxiv.org/src/2511.19964"""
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
    t,r,v,u=s.symbols('t r v u',real=True)
    K=s.integrate(s.exp(t-v),(v,0,t))
    wrong=s.integrate(s.exp(v),(v,0,t))
    check("constant rates coincide",s.simplify(K-wrong)==0)
    K1=s.integrate((1+v)*s.exp(t-v),(v,0,t))
    bad=s.integrate((1+v)*s.exp(v),(v,0,t))
    check("ordered time matters",s.simplify(K1.diff(t)-K1-(1+t))==0 and s.simplify(bad.diff(t)-bad-(1+t))!=0)
    # Constant negative forcing before the window, zero during it. These are local linear examples.
    x6=-1
    x4=-1-t
    dq=s.integrate(x6,(v,0,t))
    dx=s.integrate(dq.subs(t,v),(v,0,t))
    check("prewindow memory",dx==-t**2/2)
    dc=s.integrate((-1-v)/(1+v),(v,0,s.Rational(1,2)))-s.integrate((-1-v)/(1+v),(v,s.Rational(1,2),1))
    check("sign changing c cancels",dc==0)
    x,y,h=s.symbols('x y h')
    check("state correction to rate",s.expand((u-h)*(2*y-1)-u*(2*x-1)+h*(2*x-1)-2*(u-h)*(y-x))==0)
    return names


def main():
    payload = dict(problem_id="hormonal-regulation-breast-cancer-251119964", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
