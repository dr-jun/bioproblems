# PMC4239380 · Methods, PMC XML Equ1–Equ3 and matched full-text PDF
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


a,b,t,d,l,c,m=s.symbols('a B t d l c m',positive=True)
L=b*(1-s.exp(-a*(t+c-d-l)))
zero('clock shift',s.diff(L,d)-s.diff(L,l))
zero('rate',s.diff(L,t)-a*(b-L))
zero('saturation',s.limit(L,t,s.oo)-b)
zero('single cell log',L.subs({d:0,l:0,t:0,c:0}))
zero('delay transfer',L.subs({d:d+1,l:l-1},simultaneous=True)-L)
zero('colonization elasticity',s.diff(m*t**Q(663,1000),t)*t/(m*t**Q(663,1000))-Q(663,1000))
zero('delay collapse',L.subs({d:2,l:3})-L.subs({d:4,l:1}))


payload = dict(problem_id='perforin-dependent-direct-cytotoxicity-61476459813244', source_xml_sha256='41b069c12cf245349c463387d4a439fcc6198a398de80f05044d36f9aa1e3858',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
