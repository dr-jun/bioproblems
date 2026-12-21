"""nonmodel, Smodel, stationary, extinction and bistability remark
https://arxiv.org/src/2509.11048"""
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
    R=s.Rational
    z=4/(R(7,2)**2*R(3,2))
    c1=z*R(2,7)
    c3=z*R(2,3)
    b=1+2*c1+c3
    y=s.Symbol("y")
    check("exact maximum",s.expand((-y**2+b*y)/100+(y-b/2)**2/100-b**2/400)==0)
    check("stationarity sufficient condition",400*z/b**2==R(829785600,15358561)>1)
    check("extinction sufficient condition",R(4,100)/R(3,2)==R(2,75)<1)
    N,A,I,E,p,q,t,m,h,l=s.symbols("N A I E p q t m h l",positive=True)
    X=N+A+I+E
    drift=N*(l*(1-X)-1-p-q)+A*(l*(1-X)-1-q-t)+p*N+I*(l*(1-X)-1-q-m/(h+I))+t*A+E*(l*(1-X)-1)+q*(N+A+I)
    check("all transitions cancel",s.simplify(drift-((l-1)*X-l*X**2-m*I/(h+I)))==0)
    check("corrected logarithmic bound",s.expand(4*sum(y*y for y in (N,A,I,E))-X**2-sum((u-v)**2 for i,u in enumerate([N,A,I,E]) for v in [N,A,I,E][i+1:]))==0)
    return names


def main():
    payload = dict(problem_id="bistability-noise-induced-evasion-tumor-250911048", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
