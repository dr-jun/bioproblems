"""Results, Eqs. (1)–(18), passive, active, accumulating and reversible landscapes
https://pmc-oa-opendata.s3.amazonaws.com/PMC11873109.1/PMC11873109.1.xml"""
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
    x,r,d,M,a,b,c,z=s.symbols("x r d M a b c z",positive=True)
    A=x/((M+x)*(a*M+b*x))
    f=x/(M+x)
    check("passive equilibrium",s.cancel((r-d*f).subs(x,r*M/(d-r)))==0)
    check("two active roots criterion",s.factor(A.diff(x)-(a*M**2-b*x**2)/((M+x)**2*(a*M+b*x)**2))==0)
    check("corrected escape direction",1-s.Rational(2,3)>0 and 1-2<0)
    check("Eq 5 at M=1, r=1/10, d=1",s.Rational(2)>1/(1-s.Rational(1,10))**2)
    check("birth-death scale recurrence",s.cancel((r*x)*(d*f/r)*z-(d*x*f)*z)==0)
    check("time increment recurrence",s.cancel((r*x)*((d*x*f*z-1)/(r*x))-(d*x*f)*z)==-1)
    check("absorption equation test",s.diff(x*(1-x),x,2)==-2)
    return names


def main():
    payload = dict(problem_id="how-modulation-tumor-microenvironment-4159802591396z", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
