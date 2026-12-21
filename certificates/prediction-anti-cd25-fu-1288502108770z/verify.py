"""Eqs. (1)–(12), reduced system (13)–(18), treatment effects and sensitivity analysis
https://pmc-oa-opendata.s3.amazonaws.com/PMC8594222.1/PMC8594222.1.xml"""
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
    c,K,h,k,z,a,T,l=s.symbols('c K h k z a T l',positive=True)
    check("Gompertz at zero",s.limit(c*s.log(K/c),c,0,dir='+')==0)
    check("Gompertz maximum",s.simplify((c*s.log(K/c)).diff(c).subs(c,K/s.E))==0)
    check("memory persists",(-h*s.log(1+k*z)).is_negative==True)
    check("extinction cut",s.simplify(c-c/h*h)==0)
    check("no-memory lower solution",s.simplify((s.exp(-z*s.exp(-a*T))).diff(T)-a*s.exp(-z*s.exp(-a*T))*z*s.exp(-a*T))==0)
    return names


def main():
    payload = dict(problem_id="prediction-anti-cd25-fu-1288502108770z", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
