"""Development of PACER, Estimation of passenger mutation rate, clone fitness and age, Extended Data
https://pmc-oa-opendata.s3.amazonaws.com/PMC10360040.1/PMC10360040.1.xml"""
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
    t,a,m,u,v,y=s.symbols('t a m u v y')
    mean=lambda T,q:m*T+q*(t-T)+a
    check("mean fibre",s.cancel(mean(u,(y-a-m*u)/(t-u))-y)==0)
    check("two clocks",s.expand((mean(u,v)-mean(u,v).subs(t,t-2))/2-v)==0)
    check("positive alternatives",mean(20,2).subs({t:60,m:1,a:0})==mean(40,3).subs({t:60,m:1,a:0})==100)
    b=s.Rational(13,10)
    x=s.symbols('x',nonnegative=True)
    p=s.integrate(b*(1-x)**(b-1),(x,s.Rational(1,2),1))
    check("published prior tail",s.simplify(p**10-s.Rational(1,8192))==0 and p<s.Rational(1,2))
    q=s.log(s.Rational(3,2))/s.log(2)
    check("corrected tail",s.simplify(s.exp(-s.log(2)*q))==s.Rational(2,3))
    return names


def main():
    payload = dict(problem_id="aberrant-activation-tcl1a-promotes-41586023058061", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
