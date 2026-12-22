"""Independent mathematical checks. PMC11348062, Eqs. (1)–(16), Methods, refractory period and passive transport."""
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

b,m,h,t,u,p,w,r=s.symbols('b m h t u p w r',positive=True)
mass1=s.integrate(s.exp(-b*u),(u,0,t))
mass2=s.integrate(s.exp(-b*t-(b+h)*(u-t)),(u,t,s.oo))
same('G2 occupancy before delay',mass1,(1-s.exp(-b*t))/b)
same('G2 tail',mass2,s.exp(-b*t)/(b+h))
same('steady flux',h*mass2+b*(mass1+mass2),1)
den=(b+m)*s.exp(-b*t)-m
H=b*m/den
same('Eq 16 flux matching',((h*mass2-m*(mass1+mass2)).subs(h,H)),0)
same('no latency',H.subs(t,0),m)
same('zero dilution limit',s.limit(H,b,0),m/(1-m*t))
same('critical delay',den.subs(t,s.log(1+b/m)/b),0)
same('transport cancellation',p*(w-r*p+r)+(1-p)*(w-r*p),w)
same('strict tail loss',s.diff(den,t),-b*(b+m)*s.exp(-b*t))

report = dict(problem_id="cellular-energy-cycle-mediates-2advs202400719", tool="sympy-"+s.__version__, verified=True,
              source_sha256="5e6fa8989390d6aca45c08dc6ebde075863e7e6a7cfcfd4104637338ce7159ca", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
