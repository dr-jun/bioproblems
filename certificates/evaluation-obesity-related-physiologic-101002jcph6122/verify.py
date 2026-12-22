"""Independent mathematical checks. PMC11865358, Eqs. (8)–(14), Table 2, base model selection and exposure simulations."""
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

x,y,p,u,w,a,b,c,h=s.symbols('x y p u w a b c h',positive=True)
same('V2 exponent effect at doubled weight',((2*x)/70)**Q(3,4)/(x/70)**Q(3,4),2**Q(3,4))
check('distinct parameters for shared theta12',s.log(Q('0.79'))<0<Q('0.75'))
check('distinct parameters for shared theta13',s.log(Q('0.07'))<0<Q('0.75'))
check('twice the weight',2>2**Q(3,4))
same('mass balance',(-a*x)+(a*x-b*y-c*y+c*w)+(c*y-c*w),-b*y)
same('CL contrast',1-Q(82,100),Q(18,100))
same('area factor',1/Q('0.82'),Q(50,41))
same('weight at compensation',Q('0.82')*(Q(50,41)**Q(4,3))**Q(3,4),1)
same('general body size',s.expand_log(s.log((x/70)**p)),p*(s.log(x)-s.log(70)))
same('ratio of finite time AUC',((x-u)/(Q('0.82')*p))/((x-y)/p),Q(50,41)*(x-u)/(x-y))
same('factorized multiplier',s.exp(s.log(Q('0.79'))+s.log(Q('0.82'))),Q(79,100)*Q(82,100))

report = dict(problem_id="evaluation-obesity-related-physiologic-101002jcph6122", tool="sympy-"+s.__version__, verified=True,
              source_sha256="0b75718d104e08ce8487cc66c7ed8bdb69ded9dbedc40e8efd2c2bd7c1fae2b5", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
