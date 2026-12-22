# PMC4227658 · Fiber network model, Eq. (1), imposed displacement and strain fields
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


a,b,h,r,d,x=s.symbols('a b h r d x',positive=True)
E=(a*x**2+b*(d-x)**2)/2
eq=b*d/(a+b)
zero('stationary',s.diff(E,x).subs(x,eq))
zero('curvature',s.diff(E,x,2)-a-b)
zero('energy gap',E-E.subs(x,eq)-(a+b)*(x-eq)**2/2)
zero('effective',s.diff(E.subs(x,eq),d,2)-a*b/(a+b))
zero('same stiffness',Q(2*2,2+2)-Q(3,1)*Q(3,2)/(3+Q(3,2)))
zero('stiff limit',s.limit(eq,b,s.oo)-d)
zero('slack limit',s.limit(a*b/(a+b),b,0))


payload = dict(problem_id='three-dimensional-computational-model-nalpone0111896', source_xml_sha256='608f74feb4a45d8fdde285e1eb29a7c19e469e151dac96e5c7bc69066e4bab10',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
