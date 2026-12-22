# PMC11908799 · Methods, StatOT and lineage-marking gene heat maps, consistent and variable genes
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


x,y,a,b,t,z=s.symbols('x y a b t z')
T=(x*a+y*b)/(x+y)
zero('time shift',((a+t)*x+(b+t)*y)/(x+y)-T-t)
zero('perturbation',((x-z)*a+(y+z)*b)/(x+y)-T-z*(b-a)/(x+y))
zero('invariance',T.subs({x:z*x,y:z*y},simultaneous=True)-T)
zero('relative entropy kernel',s.exp(-z*a/(z*b))-s.exp(-a/b))
test('signed failure',T.subs({a:0,b:1,x:-1,y:2})>1)
zero('spacing midpoint',(a+b)/2-(a+2*(a+b)/2+b)/4)


payload = dict(problem_id='dynamics-hematopoiesis-over-lifespan-41592024024950', source_xml_sha256='ece35ab2b2686ed9b5ae9bd52baf09259e168872de9f4323b3a7f58dbb8ed66c',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
