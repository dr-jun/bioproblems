"""eq:plim, One dimensional traveling waves, eqtwpos, eqtwneg, Wxpos, Gex
https://arxiv.org/src/1409.6007"""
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
    a,P,x=s.symbols("a P x",positive=True)
    b=s.sqrt(1+a**2)
    v=P/(a+b)
    left=P-b*v*s.exp(x/b)
    right=a*v*s.exp(-x/a)
    pressure=(left+a*a*P)/b**2
    check("inside balance",s.simplify(left-a*a*left.diff(x,2)-pressure)==0 and s.simplify(left.diff(x,2)+P-pressure)==0)
    check("exterior balance",s.simplify(right-a*a*right.diff(x,2))==0)
    check("both traces",all(s.simplify((left-right).diff(x,n).subs(x,0))==0 for n in (0,1)))
    check("flux trace",s.simplify(right.diff(x).subs(x,0)+v)==0)
    check("jump",s.simplify(pressure.subs(x,0)-P*a/b)==0)
    check("elastic limit",s.limit(v,a,0)==P and s.limit(P*a/b,a,0)==0)
    check("numerical decay lengths",v.subs({a:3,P:7}).evalf()>1 and v.subs({a:3,P:7}).evalf()<1.2)
    return names


def main():
    payload = dict(problem_id="incompressible-limit-mechanical-tumor-growth-14096007", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
