"""Independent mathematical checks. PMC13005684, Figs. 2, 4, 5, Methods, MathML jats-math-1 to jats-math-3."""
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

a,b,k,t,x,d=s.symbols('a b k t x d',positive=True)
bad=b+(a-a)*s.exp(-k*t)
good=b+(a-b)*s.exp(-k*t)
same('literal start',bad.subs(t,0),b)
same('literal slope',s.diff(bad,t),0)
same('fixed start',good.subs(t,0),a)
same('fixed plateau',s.limit(good,t,s.oo),b)
same('fixed ODE',s.diff(good,t),-k*(good-b))
same('half time',good.subs(t,s.log(2)/k),(a+b)/2)
same('inverse',good.subs(t,s.log((a-b)/(x-b))/k),x)
same('co-release determinant',s.Matrix([1-s.exp(-k*t),1-s.exp(-d*t)]).jacobian([k,d]).det(),t**2*s.exp(-(k+d)*t))
same('relative rates at 48 and 114',(s.log(2)/48)/(s.log(2)/114),Q(19,8))
same('half response',(100/(1+x/d)).subs(x,d),50)
same('combination edge',Q(1,3)+Q(2,3),1)

report = dict(problem_id="peptomer-linkers-enable-kinetic-2adhm202504277", tool="sympy-"+s.__version__, verified=True,
              source_sha256="86a88845694c07274158e123ea565b0a7b8d95b38ca084f598631fd122e89d2a", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
