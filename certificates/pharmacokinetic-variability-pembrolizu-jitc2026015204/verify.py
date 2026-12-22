"""Independent mathematical checks. PMC13331044, Determination and validation of the PK model, V and Cl equations, Fig. 3, Statistics."""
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

q,d,v,a,b,t,r,x,y=s.symbols('q d v a b t r x y',positive=True)
z=d/v
P=z/(1-q)
H=2*z/(1-q**2)
same('peak ratio',H/P,2/(1+q))
same('trough ratio',H*q*q/(P*q),2*q/(1+q))
same('first switch peak',(q*P+2*z)/P,2-q)
same('switch overshoot',q*P+2*z-H,z*q/(1+q))
same('peak convergence',q**2*(H+x)+2*z,H+q**2*x)
same('area factor',H*(1-q**2),2*P*(1-q))
same('scaled finite infusion peak',2*r*z/(1-q**2)/(r*P),2/(1+q))
same('covariate transformation',110*a**(-Q('1.29'))*b**Q('1.86')/(5339*a**(-Q('1.02'))*b**Q('1.64')),Q(110,5339)*a**(-Q('0.27'))*b**Q('0.22'))
same('CV scaling',100*r*x/(r*y),100*x/y)
same('elimination at no change',s.limit(2/(1+q),q,1),1)
same('kinetic separation',2/(1+q)+2*q/(1+q),2)

report = dict(problem_id="pharmacokinetic-variability-pembrolizu-jitc2026015204", tool="sympy-"+s.__version__, verified=True,
              source_sha256="9a7ca933d2dc03a2deab1c3114c40679c63bd5c62971334582f1c69ba458c299", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
