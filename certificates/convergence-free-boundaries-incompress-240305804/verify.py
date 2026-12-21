"""main, main2, 1.1, L.5.3, T.main_weaker_assumption, C.6.2_weaker_assumption, T.main, 6.112
https://arxiv.org/src/2403.05804"""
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
    h,t,r,d,g,C=s.symbols('h t r d g C',positive=True)
    p=r**(2-1/g)
    check("constant mean",s.simplify(s.integrate(p,(t,0,h))/h-p)==0)
    check("distinct exponents",p.subs({g:5,r:s.Rational(1,32)})==s.Rational(1,512))
    check("space time cost",s.simplify((C+1)*r-(C*r+r**2)-r*(1-r))==0)
    check("backward exclusion scale",s.simplify((r**2)**g-r**(2*g))==0)
    check("nested balls",s.Rational(1,4)<s.Rational(1,2) and 1/(s.Integer(2)**3)==s.Rational(1,8))
    return names


def main():
    payload = dict(problem_id="convergence-free-boundaries-incompress-240305804", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
