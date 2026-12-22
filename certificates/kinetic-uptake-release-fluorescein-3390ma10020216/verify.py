"""Reproducible checks for PMC5459203 · Eq. (1), Figs. 2–5, bulk diffusion estimate and Methods."""
import hashlib
import json
from pathlib import Path
import sympy as s
Q = s.Rational
checks = {}


def check(name, predicate, value=True):
    if not bool(predicate) or name in checks:
        raise ValueError(name)
    checks[name] = str(value)


def zero(name, expression):
    check(name, s.simplify(expression) == 0, 0)


c,k,a,V,m,x,y,A,b=s.symbols('c k a V m x y A b',positive=True)
load=a*c/(c+k)
zero('half saturation',load.subs(c,k)-a/2)
zero('capacity',s.limit(load,c,s.oo)-a)
zero('inventory monotonicity',s.diff(V*c+load,c)-V-a*k/(c+k)**2)
B=V*k+a-m
root=(-B+s.sqrt(B**2+4*V*m*k))/(2*V)
zero('positive concentration',s.expand(V*root**2+B*root-m*k))
zero('desorption bound',s.cancel(load/(V*c+load)-a/(V*(c+k)+a)))
for mass,rounded in [('4.4',11),('11.7',28)]:
    u=1000*Q(mass)/Q('412.3')
    check('molar '+mass,abs(u-rounded)<Q(1,2),u)
for mass,rounded in [('649.4','1.6'),('413.5','1.0')]:
    u=Q(mass)/Q('412.3')
    check('amount '+mass,abs(u-Q(rounded))<Q(1,20),u)
zero('2 mL amount',Q('0.1')*2/Q('412.3')-Q(2,4123))
tau=lambda z:A/z+b
zero('external prefactor',(tau(x)-tau(y))*x*y/(y-x)-A)
zero('internal delay',(x*tau(x)-y*tau(y))/(x-y)-b)
zero('equal times',tau(A/b)-2*b)
zero('diffusion scale',(Q(25,10**9)**2)/60-Q(1,96*10**15))


payload = dict(problem_id='kinetic-uptake-release-fluorescein-3390ma10020216', source_xml_sha256='85d90972291f0891be051af6f5b4b8d03aafc22b04d4dad0043fbf1e400b8be9',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
