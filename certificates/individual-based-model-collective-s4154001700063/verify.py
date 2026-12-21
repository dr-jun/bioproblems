"""PMC5460121, (1)–(4b), confluent migration and treatment comparisons
https://pmc-oa-opendata.s3.amazonaws.com/PMC5460121.1/PMC5460121.1.xml"""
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
    a,r,d,m,h,t=s.symbols('a r d m h t',positive=True)
    f=2*(s.exp(-2*a*(r-d))-s.exp(-a*(r-d)))
    check('rest',f.subs(r,d)==0)
    check('spring slope',s.diff(f,r).subs(r,d)==-2*a)
    check('peak attraction',s.simplify(f.subs(r,d+s.log(2)/a))==-s.Rational(1,2))
    J=s.Matrix([[-h,1],[-m*h/t,-1/t]])
    z=s.Symbol('z')
    check('memory spectrum',s.cancel(t*J.charpoly(z).as_expr()-(t*z**2+(1+t*h)*z+h*(1+m)))==0)
    check('underdamped example',J.subs({h:1,t:1,m:1}).eigenvals()=={-1-s.I:1,-1+s.I:1})
    check('centroid response',s.simplify(s.diff(t*(1-s.exp(-r/t)),r)-s.exp(-r/t))==0)
    return names


def main():
    payload = dict(problem_id="individual-based-model-collective-s4154001700063", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
