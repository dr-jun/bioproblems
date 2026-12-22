"""Independent mathematical checks. PMC4238020, Figs. 2c, 3e–g, 5b, Results on telegraph switching and intrinsic noise."""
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

a,b,d,e,g,t=s.symbols('a b d e g t',positive=True)
r=a+b
p=a/r
m=e*p/d
u=(a*m+e*p)/(r+d)
w=e*u/d+m
same('switch stationary flow',a*(1-p),b*p)
same('birth and loss',e*p,d*m)
same('mixed moment flow',a*(m-u)-b*u+e*p-d*u,0)
same('second moment flow',e*(2*u+p)+d*(m-2*w),0)
same('Fano excess',(w-m**2)/m-1,e*b/(r*(r+d)))
same('copy number intrinsic variation',g*(w-m**2)/(g*m)**2,1/(g*m)+d*b/(g*a*(r+d)))
same('limit of rapid switching',s.limit((1+e*b/(r*(r+d))).subs({a:a*t,b:b*t}),t,s.oo),1)
same('same duty fraction, changed rates',(a*t)/(r*t),p)
same('fraction of detected ON events with uniform phase',s.integrate(s.exp(-b*t),(t,0,d))/d,(1-s.exp(-b*d))/(b*d))
check('serum burst rounds to 3.46',abs(Q(211,100)*Q(164,100)-Q(346,100))<Q(1,200))
check('2i burst rounds to 6.69',abs(Q(211,100)*Q(317,100)-Q(669,100))<Q(1,200))

report = dict(problem_id="stochastic-promoter-activation-affects-01038srep07125", tool="sympy-"+s.__version__, verified=True,
              source_sha256="8468c27a571ae050f2694b53bd6360bb67ee49860b2a442d9bc945d1e3822920", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
