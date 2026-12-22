# PMC13197843 · Eqs. (1)–(3), equivalent diameter and Table S2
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


a,b,d,t,p,h=s.symbols('a b d t p h',positive=True)
hyd=lambda x,y:Q(13,10)*(x*y)**Q(5,8)/(x+y)**Q(1,4)
zero('scaled channel',hyd(t*a,t*b)-t*hyd(a,b))
zero('shape ratio',(hyd(a,b)/hyd(s.sqrt(a*b),s.sqrt(a*b)))**8-4*a*b/(a+b)**2)
zero('penalty',1-4*a*b/(a+b)**2-(a-b)**2/(a+b)**2)
zero('symmetric daughter',(d/2**Q(1,3))**3*2-d**3)
zero('area surplus',(a*a+b*b)**3-(a**3+b**3)**2-a*a*b*b*(3*a*a+3*b*b-2*a*b))
zero('upper area gap',2*(a**3+b**3)**2-(a*a+b*b)**3-(a-b)**2*(a**4+2*a**3*b+2*a*b**3+b**4))
zero('triplet',1-(1-p)**2-(2*p-p*p))
zero('fourth cell increment',1-(1-p)**3-(1-(1-p)**2)-p*(1-p)**2)
zero('two junction overlap',2*p-h-(1-(1-p)**2)-(p*p-h))


payload = dict(problem_id='capillary-bifurcations-mechanically-di-asnexuspgag166', source_xml_sha256='91b053a2ab3576879d72da5d7022d66153a97dd52afbda9a3ba8c074203b5d61',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
