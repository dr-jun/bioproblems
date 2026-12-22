"""Reproducible checks for PMC8054914 · STAR Methods, SpoilSport, nrpcc and Fig. S2, Fig. 3."""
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


p = s.symbols('p',positive=True)
def mass(n,k):
    return s.binomial(n,k)*p**k*(1-p)**(n-k)
for n,t in [(3,2),(4,2),(6,0),(8,3),(20,2)]:
    key=f'{n}-{t}'
    a=s.expand(sum(mass(n,i) for i in range(t+1,n+1)))
    b=s.expand(sum(i*mass(n,i) for i in range(t+1,n+1)))
    c=s.expand(sum(i**2*mass(n,i) for i in range(t+1,n+1)))
    zero(key+' tail',a+sum(mass(n,i) for i in range(t+1))-1)
    zero(key+' bias numerator',s.expand(b-n*p*a-n*p*(1-p)*mass(n-1,t)))
    zero(key+' slope times p(1-p)',s.expand(p*(1-p)*(s.diff(b,p)*a-b*s.diff(a,p))-(c*a-b*b)))
    zero(key+' sensitivity',s.expand(s.diff(a,p)-n*mass(n-1,t)))
    if n==4:
        z=a.subs(p,Q(1,2))
        check('printed mass',z/(1-z)==Q(5,11),z/(1-z))
        check('inverse survival',1/z==Q(16,5),1/z)
        check('normalized conditional fraction',(b/(n*a)).subs(p,Q(1,2))==Q(4,5),Q(4,5))
        zero('ratio correction',s.cancel(4*mass(4,4)/(4*mass(4,4)+mass(4,3))-p))
prob=a.subs(p,Q(3,20))
check('threshold power',Q(59,100)<prob<Q(60,100),prob)
check('reads expectation',20*Q(3,20)==3)


payload = dict(problem_id='characterizing-genetic-intra-tumor-jcell202103009', source_xml_sha256='b63d976d15e509842802d7634ed51f7908c57d4bedf0310be8b43eb9b37a8e93',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
