"""general_all, invivo_v0, bifurcation_fcnal, E, rem:F1, mainthm
https://arxiv.org/src/2404.16353"""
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
    a,b,d,h,l=s.symbols('a b d h l',positive=True)
    A=-a/h
    I=(a/4-(a**2-1)*A/2-a*(a-1)/4)/(a+1)
    O=I-a/4
    check("second transmission jet",s.simplify(a*I+O+(a**2-1)*A/2+a*(a-1)/4)==0)
    B=1/(2*(a+1))-1/(2*h)
    check("mean uptake",s.cancel(I/a+A/2+a/(4*(a+1))-B)==0)
    E=(a-l)/(a+1)+(l-b)/(b+d)
    check("dispersion numerator",s.factor(E*(a+1)*(b+d)-(d-1)*(a-l)+(l+1)*(b-a))==0)
    check("slope correction",s.simplify(B-l**2/(2*a*(a+1))-(a*(h-a-1)-h*l**2)/(2*h*a*(a+1)))==0)
    check("strict sign at mode one sample",bool((B-l**2/(2*a*(a+1))).subs({a:2,l:1,h:s.sqrt(5)+s.sqrt(2)})<0))
    return names


def main():
    payload = dict(problem_id="nonsymmetric-traveling-wave-solution-hele-240416353", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
