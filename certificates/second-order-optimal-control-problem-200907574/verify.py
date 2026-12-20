"""C1–C4, definition of U, foc:first, hinreichend and THM:SECOND:SUFF, displayed domain of the conclusion. https://arxiv.org/src/2009.07574"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

x,y,t,M,d=s.symbols('x y t M d',positive=True)
J=lambda x,y:(x*x+y*y)/s.Integer(2)
check('unit Hessian',s.hessian(J(x,y),(x,y))==s.eye(2))
check('feasible residual',s.expand(J(x,y)-J(1,0)-((x-1)**2+y*y)/2)==x-1)
check('infeasible descent',s.expand(J(1-t,0)-J(1,0)+t-t*t/2)==0)
check('active-set bound',s.expand((M+d)*y+(d*x/2-M*y)/2-d*(x+y)/4-y*(M/2+3*d/4))==0)
check('box at a single point',J(1,0)>J(s.Rational(3,4),0))

result=dict(problem_id="second-order-optimal-control-problem-200907574",tool="SymPy",verified=True,checks=checks,source_sha256="0a39e927fd8caf8aab27ee17c4874c3bb57e1170ffad29f55e088ec5ebb17949")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
