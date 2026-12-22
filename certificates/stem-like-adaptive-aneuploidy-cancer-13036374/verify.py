"""Independent mathematical checks. 1303.6374, Eqs. (1)–(4), aneuploidy error threshold and A Diversification Factor."""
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

x,c,a=s.symbols('x c a',positive=True)
same('threshold',s.simplify(s.exp(c*x)*s.exp(-x)**c),1)
same('linearization error',s.limit((x-1+s.exp(-x))/x**2,x,0),Q(1,2))
same('threshold monotonicity',s.diff(1-s.exp(-a/c),c),-a*s.exp(-a/c)/c**2)
same('heterogeneous fidelity gap',((x+a)/2)**2-a*x,(x-a)**2/4)
check('strict at equality fails',2*(1-Q(1,2))==1)
check('counterexample to sufficiency of linear threshold',2*(1-Q(3,5))<1 and Q(3,5)<Q(2,3))
for sigma in [100,1000]:
    z=1-s.Integer(sigma)**(-Q(1,100))
    check(str(sigma)+' exact window',Q(45,1000)<z<Q(67,1000))
    check(str(sigma)+' strict inclusion',z<s.log(sigma)/100)

report = dict(problem_id="stem-like-adaptive-aneuploidy-cancer-13036374", tool="sympy-"+s.__version__, verified=True,
              source_sha256="ac4726214497358a0f37205bec1cfcec8a18ffd72de3719d6d105d70c1283430", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
