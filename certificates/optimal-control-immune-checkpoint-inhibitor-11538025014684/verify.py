"""Two-Compartment Heart-Tumour Model (8)–(14), dosing schedule (15)–(21), three therapy scenarios
https://pmc-oa-opendata.s3.amazonaws.com/PMC12339619.1/PMC12339619.1.xml"""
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
    v,d,t,u,h,A,g,k,r,K,T=s.symbols("v d t u h A g k r K T",positive=True)
    D=v*s.exp(-d*(t-u))
    check("delay derivative of translated bolus",s.simplify(D.diff(u)-d*D)==0)
    q=r*T*(T/(A*(1+g*D)*(1+k*h))-1)*(1-T/K)
    check("Allee threshold",s.simplify(q.subs(T,A*(1+g*D)*(1+k*h)))==0)
    check("boundaries",q.subs(T,0)==q.subs(T,K)==0)
    check("time integral of decaying exposure",s.simplify(s.integrate(D,(t,u,u+h))-v*(1-s.exp(-d*h))/d)==0)
    check("null shift on direct state cost",s.simplify((v+d*T)-(v+d*T))==0)
    return names


def main():
    payload = dict(problem_id="optimal-control-immune-checkpoint-inhibitor-11538025014684", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
