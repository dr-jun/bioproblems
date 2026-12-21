"""Eqs. (2)–(11), (13)–(21), Fig. 2b, Tables 2–3
https://pmc-oa-opendata.s3.amazonaws.com/PMC8511114.1/PMC8511114.1.xml"""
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
    a,b,c,d,z,t=s.symbols('a b c d z t',positive=True)
    M=s.Matrix([[-a-c,b,d],[a,-b,0],[c,0,-d]])
    S=a+b+c+d
    P=b*(c+d)+a*d
    D=z**2+S*z+P
    check("three amounts conserved",s.ones(1,3)*M==s.zeros(1,3))
    check("relaxation polynomial",s.expand((z*s.eye(3)-M).det()-z*D)==0)
    check("initially emulsified transfer",s.cancel((z*s.eye(3)-M).inv()[2,1]-b*c/(z*D))==0)
    check("strict bracketing",s.expand(D.subs(z,-a-b)+a*c)==0 and s.expand(D.subs(z,-c-d)+a*c)==0)
    l,h=s.symbols('l h',positive=True)
    B=1-(h*s.exp(-l*t)-l*s.exp(-h*t))/(h-l)
    check("zero initial slope",B.subs(t,0)==0 and B.diff(t).subs(t,0)==0)
    check("curvature",s.cancel(B.diff(t,2).subs(t,0)-h*l)==0)
    check("rate recovery",s.expand((P-d*(S-c-d))-b*c)==0)
    check("relative shortfall",1-s.Rational(77,87)==s.Rational(10,87) and 1-s.Rational(76,87)==s.Rational(11,87))
    return names


def main():
    payload = dict(problem_id="reverse-dialysis-can-be-harm2021121093", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
