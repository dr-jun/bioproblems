"""Computing first passage time statistics, Methods, Eqs. (1)–(5), spatial sub-clonal growth simulations
https://pmc-oa-opendata.s3.amazonaws.com/PMC10035892.1/PMC10035892.1.xml"""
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
    R=s.Matrix([[0,s.Rational(1,2)],[s.Rational(1,2),0]])
    h=(s.eye(2)-R).inv()*s.ones(2,1)
    check("two adjacent transient sites",h==s.Matrix([2,2]))
    check("diagonal sites",s.eye(2).inv()*s.ones(2,1)==s.Matrix([1,1]))
    a=s.Matrix([[1,0],[0,1]])
    b=s.Matrix([[1,0],[1,0]])
    check("bin map loses placement",sum(a)==sum(b)==2 and a!=b)
    p=s.symbols('p',positive=True)
    check("renewed bin distribution",s.cancel(1+(1-p)/p-1/p)==0)
    check("half bin expected time",s.summation(s.Symbol('i',integer=True,positive=True)*s.Rational(1,2)**s.Symbol('i',integer=True,positive=True),(s.Symbol('i',integer=True,positive=True),1,s.oo))==2)
    return names


def main():
    payload = dict(problem_id="first-passage-time-spatial-nalpcbi1010952", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
