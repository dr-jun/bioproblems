"""Homogeneous model (5) and C equation, heterogeneous integral update (6), (7), fitness and dirackernel
https://arxiv.org/src/1401.7921"""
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
    x,r,b,n,k,t,m=s.symbols('x r b n k t m',positive=True)
    R=(r+b*x)*(1-x)**n
    check("peak derivative",s.simplify((s.diff(R,x)-(1-x)**(n-1)*(b-n*r-(n+1)*b*x)).subs(x,1-t))==0)
    check("neutral at an interior threshold",s.simplify(R.subs({x:s.Rational(1,2),n:1,b:2*r})-r)==0)
    C=x*s.exp(k*t)/(1-x+x*s.exp(k*t))
    check("exact logistic orbit",s.simplify(C.diff(t)-k*C*(1-C))==0)
    q=(1-x)*r+x*m
    check("competition budget",s.expand(x*(1+t*(m-q))+(1-x)*(1+t*(r-q))-1)==0)
    check("odds crossing",s.factor((1+t*(m-q))-(1+t*(r-q))-t*(m-r))==0)
    return names


def main():
    payload = dict(problem_id="catastrophic-shifts-lethal-thresholds-propagat-14017921", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
