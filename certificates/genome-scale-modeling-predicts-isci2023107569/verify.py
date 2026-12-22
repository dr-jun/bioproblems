"""Independent mathematical checks. PMC10474475, INIT reaction weights, Fig. 4, enzyme knockout distance."""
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

a,b,h=s.symbols('a b h',positive=True)
x,y=s.symbols('x y',real=True)
score=1-(1-y)/(1-x)
same('cosine score',score,(y-x)/(1-x))
same('gain to percentage',100*score*(1-x),100*(y-x))
same('baseline',score.subs(y,x),0)
same('perfect angular match',score.subs(y,1),1)
same('opposite direction',score.subs({x:Q(9,10),y:-1}),-19)
same('squared chord to cosine',(a*a+b*b-2*a*b*x)-(a-b)**2,2*a*b*(1-x))
same('positive scale invariant',5*s.log(a*h/(b*h)),5*s.log(a/b))
u=s.Matrix([1,0])
v=s.Matrix([0,1])
w=3*u
same('baseline chord squared',(u-v).dot(u-v),2)
same('KO chord squared',(u-w).dot(u-w),4)
same('KO angular',1-u.dot(w)/w.norm(),0)

report = dict(problem_id="genome-scale-modeling-predicts-isci2023107569", tool="sympy-"+s.__version__, verified=True,
              source_sha256="49d4729ddbaac2d4f6d6e44724f47108d442297117de7a396a299417e4072433", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
