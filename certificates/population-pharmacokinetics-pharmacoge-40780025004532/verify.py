"""Independent mathematical checks. PMC12131839, Eqs. (1)–(10), Tables 1 and 2."""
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

x,r,t,k=s.symbols('x r t k',positive=True)
e=Q(173,250)
f=Q(141,5)*(x/Q(309,5))**e
same('typical renal function',f.subs(x,Q(309,5)),Q(141,5))
same('elasticity',s.diff(f,x)*x/f,e)
same('curvature',s.diff(f,x,2)*x*x/f,e*(e-1))
check('reported lower limit',12<f.subs(x,20)<14)
check('reported upper limit',48<f.subs(x,Q(271,2))<50)
same('binary multiplier',f*t/f,t)
same('offset and effect confounded',f*t*s.exp(r-s.log(t)),f*s.exp(r))
same('power design determinant',s.Matrix([[1,0,0],[1,k,0],[1,r,1]]).det(),k)
same('collinear design',s.Matrix([[1,0,0],[1,0,0],[1,k,1]]).det(),0)
same('dropped term at median',Q(1,100)/f.subs(x,Q(309,5)),Q(1,2820))

report = dict(problem_id="population-pharmacokinetics-pharmacoge-40780025004532", tool="sympy-"+s.__version__, verified=True,
              source_sha256="bd1f3fdae342f324dad544facedf87927faafd7ab8df4feac037258d6fa9ae31", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
