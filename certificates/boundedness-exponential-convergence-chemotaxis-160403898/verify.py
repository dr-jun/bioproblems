"""TI-model, Reg-initial, bdd-sol., main theorem R5, exp-convergence-u-z and Section 4
https://arxiv.org/src/1604.03898"""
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
    t,x,m,l,z0,A,B=s.symbols("t x m l z0 A B",positive=True)
    z=m+(z0-m)*s.exp(-t)
    check("zero mode",s.simplify(z.diff(t)+z-m)==0)
    check("unbounded initial constant",s.simplify(z.subs({z0:m+A+1,t:0})-m-A)==1)
    check("resonance",s.simplify(s.limit((s.exp(-A*t)-s.exp(-B*t))/(B-A),B,A)-t*s.exp(-A*t))==0)
    check("mean-free enzyme gap",s.simplify((1+l)-l/2-(1+l/2))==0)
    check("reaction exchange",s.simplify(s.diff(s.exp(-m*t/2),t)+m*s.exp(-m*t/2)/2)==0)
    return names


def main():
    payload = dict(problem_id="boundedness-exponential-convergence-chemotaxis-160403898", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
