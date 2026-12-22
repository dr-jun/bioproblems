"""Independent mathematical checks. PMC10503963, Eq. (1), S1 Text, MOFA utopia, nadir and NNC."""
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

x,y,U,N,a,b=s.symbols('x y U N a b',real=True)
for i,row in enumerate([[1,0],[0,1]]):
    same('zero printed range '+str(i),max(row)-row[i],0)
    same('corrected range '+str(i),min(row)-row[i],-1)
f=lambda x:(x-U)/(N-U)
same('ideal',f(U),0)
same('worst',f(N),1)
same('ordering',(f(y)-f(x))*(U-N),x-y)
same('affine invariance',(a*x+b-(a*U+b))/(a*N+b-(a*U+b)),f(x))
M=s.Matrix([[3,0,0],[1,3,0],[1,0,3],[0,2,2]])
check('first coordinate anchor minimum',min(M[:3,0])==1)
check('true first minimum',min(M[:,0])==0)
check('fourth supported',list(M*s.Matrix([1,2,2]))==[3,7,7,8])
same('conversion',Q(306,10000)*1,Q(153,5000))

report = dict(problem_id="mathematical-reconstruction-metabolic-nalpcbi1011374", tool="sympy-"+s.__version__, verified=True,
              source_sha256="9595c13c6fd555b3554d09937896c4c5e4af87dc860177fda284a042c1989556", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
