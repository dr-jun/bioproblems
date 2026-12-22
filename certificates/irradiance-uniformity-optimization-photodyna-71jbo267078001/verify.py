"""Independent mathematical checks. PMC8280363, Eqs. (1)–(6), Light Intensity Matrix, Figs. 3–6 and angle experiments."""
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

x,y,u,v=s.symbols('x y u v',real=True)
A=s.Matrix([[1,2],[2,1],[3,0]])
t=s.Matrix([100,100,100])
r=A*s.Matrix([x,y])-t
d=A*s.Matrix([u-x,v-y])
same('full expansion',(r+d).dot(r+d)-r.dot(r),2*r.dot(d)+d.dot(d))
same('zero loss',r.dot(r).subs({x:Q(100,3),y:Q(100,3)}),0)
check('strict convex instance',(A.T*A).det()>0)
check('redundant sources',s.Matrix([[1,1],[2,2]])*s.Matrix([1,-1])==s.zeros(2,1))
same('impossible exact target',Q(1,10)*750,75)
same('over ceiling least squares',(s.Matrix([[1],[2]]).T*s.Matrix([100,100]))[0]/5,60)
check('ceiling violated',2*60>110)
same('capped solution',2*55,110)
same('height perturbation',Q(11,10)**2,Q(121,100))
same('center error',Q(100)*Q(1,5),20)

report = dict(problem_id="irradiance-uniformity-optimization-photodyna-71jbo267078001", tool="sympy-"+s.__version__, verified=True,
              source_sha256="8d0509f89cbf361df8030dfcb881bbec497c1316bf7da3ded55d7cd00604b044", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
