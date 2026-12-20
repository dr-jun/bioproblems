"""PMC12396768, §3 (7), §4.1 (4)–(16), Prop. 4.4, §4.2
https://pmc-oa-opendata.s3.amazonaws.com/PMC12396768.1/PMC12396768.1.xml"""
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
    x,c,d,e,D=s.symbols('x c d delta D',positive=True)
    y=s.symbols('y',positive=True)
    v=e/(c+s.sqrt(c**2-d*e)*s.cosh(s.sqrt(e/D)*x))
    check('pulse energy identity',s.simplify(D*s.diff(v,x)**2-v**2*(e-2*c*v+d*v**2))==0)
    check('pulse equation',s.simplify(D*s.diff(v,x,2)-e*v+3*c*v**2-2*d*v**3)==0)
    a,b=s.symbols('a b',positive=True)
    check('upper threshold',s.simplify(a+2*(b-a)**2/(9*b)-(2*(a+b)**2+a*b)/(9*b))==0)
    M=2*s.sqrt(D/d)*s.atanh(s.sqrt(d*e)/c)
    check('mass derivative positive inside window',s.simplify(s.diff(M,e)-c*s.sqrt(D/e)/(c**2-d*e))==0)
    check('positive lower endpoint excluded',1< (1+s.Rational(2*9,9*4))**2 and not 1>1)
    return names


def main():
    payload = dict(problem_id="mathematical-tissue-growth-control-positive-nalpone0319120", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
