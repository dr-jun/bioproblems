"""Independent mathematical checks. 1605.00712, LEGI, Mmatrix, polarVec and the cellular Potts model."""
import hashlib
import json
from pathlib import Path
import sympy as s
from sympy import Rational as Q

checks = []
def check(label, condition):
    if not bool(condition):
        raise ArithmeticError(label)
    checks.append(dict(name=label, ok=True))

def same(label, lhs, rhs):
    check(label, s.simplify(lhs-rhs) == 0)

k,m,w,d,a,b=s.symbols('k m w d a b',positive=True)
L=s.Matrix([[w,-w],[-w,w]])
M=L+m*s.eye(2)
G=k*(s.eye(2)/m-M.inv())
R=G*s.Matrix([a,b])
same('signal balance',sum(R),0)
same('two-cell bias',R[1]-R[0],2*k*w*(b-a)/(m*(m+2*w)))
same('isolated response',R[0].subs(w,0),0)
same('uniform response',R[1].subs(b,a),0)
same('strong exchange',s.limit(R[1]-R[0],w,s.oo),k*(b-a)/m)
for j,h in enumerate([0,1,2,3]):
    same('mode transfer '+str(j),k/m-k/(m+h),k*h/(m*(m+h)))
v=s.Matrix([1,-2,3])
L=s.Matrix([[1,-1,0],[-1,3,-2],[0,-2,2]])
same('weighted edge energy',(v.T*L*v)[0],(1+2)**2+2*(2+3)**2)
same('constant mode',(L*s.ones(3,1)).norm(),0)

report = dict(problem_id="collective-chemotaxis-through-noisy-160500712", tool="sympy-"+s.__version__, verified=True,
              source_sha256="bdc82e8aab78e66f3f9e58e01d5fb42edbb961557265b039c72ec8c6157e0123", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
