# PMC3691599 · Results, mathematical model of de novo methylation, Fig. 4a,b
import json, hashlib
from pathlib import Path
import sympy as s

Q = s.Rational
checks = {}


def test(name, claim, value=True):
    if not claim or name in checks:
        raise ValueError(name)
    checks[name] = str(value)


def zero(name, expr):
    test(name, s.simplify(expr) == 0, 0)


x,w,k,h,a,g,l,b,y,q,c,t,z,u = s.symbols('x w k h a g l b y q c t z u', positive=True)
X=l*y*(1-x/k)
W=g*y*(1-w/h)
zero('off-treatment exposure invariant', X/(l*(1-x/k))-W/(g*(1-w/h)))
zero('locus capacity', X.subs(x,k))
zero('sensor capacity', W.subs(w,h))
zero('constant signal equilibrium', (X-a*x).subs(x,k*l*y/(k*a+l*y)))
zero('residual post-threshold exposure', s.integrate(y*s.exp(-b*t),(t,0,s.oo))-y/b)
zero('feedback crossing derivative', W.subs(w,c)-g*y*(h-c)/h)
for n in (2,3,6):
    v=s.symbols('v0:'+str(n))
    rates=[u-q*v[0]]+[q*(v[i-1]-v[i]) for i in range(1,n-1)]+[q*v[-2]-b*v[-1]]
    zero('enzyme budget '+str(n), sum(rates)-u+b*v[-1])
test('Fig 4 parameters at positive residual', W.subs({h:100,w:10,g:80,y:Q(1,4000)})==Q(9,500))


payload = dict(problem_id='methylation-kinetics-cpg-island-18617456150814', source_xml_sha256='c9e354a8e13cd2e807c1612941473f04c8d91049f56d5409963be4d6ae79a744',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
