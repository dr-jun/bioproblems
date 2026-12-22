"""Reproducible checks for PMC3160515 · Methods, cross-circulation Eqs. (1)–(4), Figs. 3–6."""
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


V,W,q,t,x,y=s.symbols('V W q t x y',positive=True)
a=V/(V+W)
b=1-a
k=q/V+q/W
z=s.exp(-k*t)
p=a*(x+y)+(b*x-a*y)*z
r=b*(x+y)-(b*x-a*y)*z
zero('sum',p+r-x-y)
zero('left derivative',s.diff(p,t)-q*(r/W-p/V))
zero('right derivative',s.diff(r,t)-q*(p/V-r/W))
zero('initial left',p.subs(t,0)-x)
zero('initial right',r.subs(t,0)-y)
zero('concentration',p/V-r/W-(x/V-y/W)*z)
zero('limit',s.limit(p,t,s.oo)-a*(x+y))
zero('misprint',a-a*z+b-a*z-(1-z)-(1-2*a)*z)
zero('donor start',p.subs({x:0,y:1})-a*(1-z))
for n in [1,2]:
    c=(1-s.exp(-2*n))/2
    check('volume '+str(n),[Q(43,100),Q(49,100)][n-1]<c<Q(1,2),s.N(c,10))
res=s.exp(-2*Q(66,10000)*24*12)
check('relative disequilibrium',Q(22,1000)<res<Q(23,1000),s.N(res,10))
check('capillary ratio',Q(16,1)/Q('0.012')>1274)


payload = dict(problem_id='cross-circulation-distribution-kinetic-101002jcp22796', source_xml_sha256='a6cfd5aea945dbb966659eb0798540a5463f643119f8536d6d6c90e50ab64fef',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
