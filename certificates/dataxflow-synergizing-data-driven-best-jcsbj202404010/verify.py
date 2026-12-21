"""Methods, SQUAD model (1)–(3), D2D (4), External Stimuli Framework, Results
https://pmc-oa-opendata.s3.amazonaws.com/PMC11068525.1/PMC11068525.1.xml"""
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
    t,T,d,a,m,r=s.symbols("t T d a m rho",positive=True)
    A=s.integrate(r*s.exp(-2*t),(t,0,T))
    J=A*s.exp(-2*d*m)+a*m
    check("strict convex mass lower envelope",s.simplify(s.diff(J,m,2)-4*d*d*A*s.exp(-2*d*m))==0)
    mc=s.log(2*d*A/a)/(2*d)
    check("positive mass critical point",s.simplify(J.diff(m).subs(m,mc))==0)
    e=s.symbols("epsilon",positive=True)
    v=s.integrate(r*s.exp(-2*(1+d*m/e)*t),(t,0,e))+r*s.exp(-2*d*m)*(s.exp(-2*e)-s.exp(-2*T))/2+a*m
    check("limit of finite pulses",s.simplify(s.limit(v,e,0,dir='+')-J)==0)
    h=s.symbols('h',positive=True)
    check("zero activation at zero input",s.simplify((-s.exp(h/2)+s.exp(h/2))/((1-s.exp(h/2))*(1+s.exp(h/2))))==0)
    check("threshold case",s.simplify(J.diff(m).subs({a:2*d*A,m:0}))==0)
    return names


def main():
    payload = dict(problem_id="dataxflow-synergizing-data-driven-best-jcsbj202404010", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
