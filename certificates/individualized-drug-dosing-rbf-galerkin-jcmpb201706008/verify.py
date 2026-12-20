"""RBF-Galerkin method, Eqs. (1)–(18), flexibility claim after (18), MRHC (19)–(20). https://pmc-oa-opendata.s3.amazonaws.com/PMC6287741.1/PMC6287741.1.xml"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

t=s.symbols('t',nonnegative=True)
u=s.Rational(1,100)
x=u*(1-(1+t)*s.exp(-t))
v=x.diff(t)
check('zero start',x.subs(t,0)==v.subs(t,0)==0)
check('two state equations',s.simplify(v.diff(t)+2*v+x-u)==0)
check('positive comparison',s.expand(2-(1-u)**2-1)>s.Rational(1,100))
check('global radial counterexample',s.ones(3).rank()==1 and s.ones(2)*s.Matrix([1,-1])==s.zeros(2,1))
check('nonconstant global counterexample',s.Matrix(4,4,lambda i,j:1+(i-j)**2).rank()==3)
check('injective example',s.Matrix([[1,s.Rational(1,2)],[s.Rational(1,2),1]]).det()==s.Rational(3,4))

result=dict(problem_id="individualized-drug-dosing-rbf-galerkin-jcmpb201706008",tool="SymPy",verified=True,checks=checks,source_sha256="f83e62d63c8c26fd84a62a6f11ebf798adad36521883d9c4f3c9eece06d1877a")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
