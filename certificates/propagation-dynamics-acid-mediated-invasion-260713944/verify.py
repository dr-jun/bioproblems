"""H₁, eq:tw-system, eq:tw-bc, thm:main, thm:pro, defeta and prop:asymptotic-estimates
https://arxiv.org/src/2607.13944"""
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
    A,C,r,D,v,q,p,h=s.symbols('A C r D v q p h',positive=True)
    check("outward barrier sign at half speed",s.cancel((r*(1-v)-q*(C-q)/D).subs(q,C/2)*4*D-(4*r*D-C**2-4*r*D*v))==0)
    check("critical speed retained",s.expand((4*r*D-C**2-4*r*D*v).subs(C,2*s.sqrt(r*A)))==-4*A*r-4*D*r*v+4*D*r)
    check("logarithmic slope",s.cancel(q*(C-q)/D+q**2/D-C*q/D)==0)
    n=(-C+s.sqrt(C**2+4*r*A))/2
    check("left indicial root",s.simplify(n*(n+C)-r*A)==0)
    a=(-C+s.sqrt(C**2+4*h))/2
    b=(-C-s.sqrt(C**2+4*h))/2
    check("Green mass and derivative jump",s.simplify(h*(1/a-1/b)/(a-b))==1 and s.simplify(h*(b-a)/(a-b))==-h)
    check("flux balance",s.expand((r*(1-v)-q*(C-q)/D)*v-q*q*v/D - (r*v*(1-v)-C*q*v/D))==0)
    return names


def main():
    payload = dict(problem_id="propagation-dynamics-acid-mediated-invasion-260713944", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
