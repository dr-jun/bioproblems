"""Methods, physiologically based kinetic model and sensitivity analysis, Eqs. (1)–(6), Fig. 2
https://pmc-oa-opendata.s3.amazonaws.com/PMC4770280.1/PMC4770280.1.xml"""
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
    a,q,r,d,z=s.symbols('a q r d z',positive=True)
    M=s.Matrix([[-q-a,r],[a,-r-d]])
    D=(z*s.eye(2)-M).det()
    h=r+d+a
    check("characteristic polynomial",s.expand(D-z**2-(q+h)*z-q*h-a*(d-q))==0)
    X,Y=(z*s.eye(2)-M).inv()*s.Matrix([1,0])
    check("total response",s.cancel((X+Y)*D-z-h)==0)
    check("arrested response",s.cancel(Y*D-a)==0)
    check("cancellation",s.factor(D.subs(z,-h))==a*(d-q) or s.expand(D.subs(z,-h)-a*(d-q))==0)
    f=lambda x,y,w:(X+Y).subs({a:x,q:1,r:y,d:w})
    check("two positive rate triples",s.cancel(f(1,4,3)-f(2,4,2))==0)
    check("distinct trapped responses",s.cancel(Y.subs({a:1,q:1,r:4,d:3})-Y.subs({a:2,q:1,r:4,d:2}))!=0)
    return names


def main():
    payload = dict(problem_id="physiologically-based-kinetic-model-01038srep22293", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
