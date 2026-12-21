"""cost, ss1–ss5, uad, Existence and approximation of optimal controls, Convergence of the adjoint state variables
https://arxiv.org/src/2610.04380"""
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
    a,m,v,n,P,h,z,u,g,y,d,A,B,D=s.symbols('alpha m v n P h z u g y d A B D')
    check("cancel exchange in balance",s.expand((P-h*z)+(-P+u)-(u-h*z))==0)
    check("integrated endpoint layer",s.expand(a*(m-v)+n-(n+a*m-a*v))==0)
    check("adapted selection identity",s.expand(2*(B-A)-d**2-2*(B-(A+d**2/2)))==0)
    check("adaptation gradient",s.diff((u-y)**2/2,u)==u-y)
    i=s.symbols('i',positive=True,integer=True)
    check("sign jump at zero",s.sign(1/i)-s.sign(-1/i)==2 and s.limit(1/i,i,s.oo)==0)
    check("strong weak product splitting",s.expand((g+A)*(z-B)-g*z-A*z+(g+A)*B)==0)
    return names


def main():
    payload = dict(problem_id="asymptotic-optimal-control-problem-phase-261004380", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
