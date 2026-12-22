# PMC10349186 · PK/PD Eqs. (5)–(9), EMAX fixed to 1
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


a,k,b,e,p,q=s.symbols('A K B E p q',positive=True)
r=e*a/(k+a)
zero('percent response',100*(b-b*(1-r))/b-100*r)
zero('inverse',r.subs(a,p*k/(e-p))-p)
zero('slope',s.diff(r,a)-e*k/(k+a)**2)
zero('diminishing increments',s.diff(r,a,2)+2*e*k/(k+a)**3)
zero('asymptote',s.limit(r,a,s.oo)-e)
zero('pair determinant',p*q*(q-p)/((k+p)*(k+q))-(p*q/(k+p)-q*p/(k+q)))
zero('clearance',Q('15.7')*Q('2.05')-Q('32.185'))
zero('exposure ratio',1/Q('2.05')-Q(20,41))
for y in (Q(1,4),Q(1,2),Q(3,4)):
    zero('fixed maximum '+str(y),r.subs({e:1,a:y*k/(1-y)})-y)


payload = dict(problem_id='population-pk-pd-model-01002psp412966', source_xml_sha256='f8f352e7afa57ce4e12d2d8259140332b8f7af30cb3a6115a33100caaf029590',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
