"""Independent mathematical checks. PMC3916227, VarWalker, Methods steps 1–4, logit model and random walk with restart."""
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

r=s.symbols('r',positive=True)
W=s.Matrix([[0,1,0],[Q(1,2),0,0],[Q(1,2),0,1]])
seed=s.Matrix([1,0,0]);p=r*(s.eye(3)-(1-r)*W).inv()*seed
same('mass conservation',sum(p),1)
for i,v in enumerate(p-(1-r)*W*p-r*seed):same('fixed point '+str(i),v,0)
same('restart one',p[0].subs(r,1),1)
check('periodic zero restart',s.Matrix([[0,1],[1,0]])**2==s.eye(2))
for j in [0,1,19,20,21]:
    same('geometric tail '+str(j),sum(Q(1,2)**(k+1) for k in range(j)),1-Q(1,2)**j)
check('strict empirical p threshold',[i for i in range(101) if Q(i,100)<Q(1,20)]==list(range(5)))
same('one step error decay',sum(abs(t) for t in W*s.Matrix([1,-1,0])/2),1)

report = dict(problem_id="varwalker-personalized-mutation-networ-nalpcbi1003460", tool="sympy-"+s.__version__, verified=True,
              source_sha256="6e1fbd6eaad8cb443ac7241bc3bae22d43cff1b56e805fbcb4020e8a8301ccf9", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
