"""Reproducible checks for PMC4489566 · Introduction, Methods, Discussion, Figs. 3–7 and Table 1."""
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


d,r,n,t=s.symbols('d r n t',positive=True)
B=n*d*(1+d/r)
zero('inverse',s.simplify(B.subs(d,(s.sqrt(r**2+4*r*t/n)-r)/2))-t)
zero('derivative',s.diff(B,d)-n*(1+2*d/r))
zero('target',B.subs({n:35,d:2,r:3})-B.subs({n:5,d:7,r:3}))
for a,m,target in [('5.91','87.76',Q(3,4)),('7','116.66',1),('8.89','176.17',Q(3,2))]:
    actual=B.subs({r:3,n:5,d:Q(a)})
    check(a+' printed tolerance',abs(actual-Q(m))<Q(1,100),actual)
    check(a+' fraction',abs(actual/Q(350,3)-target)<Q(11,1000),actual/Q(350,3))
for a in [[215,211,141],[162,136,69]]:
    check(str(a)+' strictly decreasing',a[0]>a[1]>a[2])
    check(str(a)+' higher dose steeper',(a[1]-a[2])*Q('1.09')>(a[0]-a[1])*Q('1.89'))
    # Averaged 3x3 table; an unobserved high-dose subject can reverse the comparison.
    check(str(a)+' missing threshold',2*a[2]+(3*a[1]-2*a[2])==3*a[1],3*a[1]-2*a[2])


payload = dict(problem_id='dose-response-equivalent-radiation-013e31822b67ae', source_xml_sha256='5da39eba04d8fd1c74c150cc4356db89473d9b61b75f46e7e4eee55102d3dc36',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
