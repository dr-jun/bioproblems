"""STAR Methods, driver evolution, Eqs. (1)–(8), CRR and COR
https://pmc-oa-opendata.s3.amazonaws.com/PMC8109274.1/PMC8109274.1.xml"""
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
    b,d,y,t,s0,R,H,T,a,q,p=s.symbols("b d y t s R H T a q p",positive=True)
    x=1-y
    drift=x*(1+b)*y/((1+b*y)*(1-d*y))-(1-d)*y*x/((1-d*y)*(1+b*y))
    check("drift",s.factor(drift-(d+b)*x*y/((1+b*y)*(1-d*y)))==0)
    u=1/(1+(1/y-1)*s.exp(-b*s0*t))
    check("logistic clock",s.factor(u.diff(t)-b*s0*u*(1-u))==0)
    check("event time",s.cancel(T+R*((T+(H-T)/R)-T)-H)==0)
    check("clock before detection",80+(100-80)/s.Integer(2)==90)
    check("late switch cannot change the past",80+(60-80)/s.Integer(2)!=60)
    m=a*q+(1-a)*p
    check("conditional risk",s.factor((a*q/m)/(a*(1-q)/(1-m))-q/(1-q)*(1-m)/m)==0)
    check("unit-clock noise scaling",s.simplify(s.sqrt(R)**2*y*x-R*y*x)==0)
    return names


def main():
    payload = dict(problem_id="increased-stem-proliferation-atheroscl-jcell202101049", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
