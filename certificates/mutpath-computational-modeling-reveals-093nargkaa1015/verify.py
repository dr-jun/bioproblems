"""Independent mathematical checks. PMC7797045, Methods, Mahalanobis distance, Grubbs test, perturbation profiles and mutation score."""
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

u=s.Matrix([[1,0],[0,1],[-1,0],[0,-1],[0,0]])
S=u.T*u/4
check('SPD covariance',S==s.eye(2)/2)
d=[s.sqrt((r*S.inv()*r.T)[0]) for r in [u[i,:] for i in range(5)]]
mean=sum(d)/5
sd=s.sqrt(sum((x-mean)**2 for x in d)/4)
same('printed upper only',(max(d)-mean)/sd,1/s.sqrt(5))
same('absolute two-sided',max(abs(x-mean) for x in d)/sd,4/s.sqrt(5))
t=s.symbols('t',positive=True)
g=4/s.sqrt(5)*s.sqrt(t*t/(3+t*t))
same('finite critical squared margin',Q(16,5)-g*g,Q(48,5)/(3+t*t))
check('opposite decisions at t=5',1/s.sqrt(5)<g.subs(t,5)<4/s.sqrt(5))
same('strict count on ties',Q(sum(1 for x in [1]*1000 if x>1),1000),0)
same('rank on ties',Q(1+1000,1001),1)
same('smallest Monte Carlo p',Q(1,1001),1-Q(1000,1001))

report = dict(problem_id="mutpath-computational-modeling-reveals-093nargkaa1015", tool="sympy-"+s.__version__, verified=True,
              source_sha256="30a7bfb1e71e0293f4e6100ae5b1032b3048f08ea1d01d4dd9116bb18eb8857b", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
