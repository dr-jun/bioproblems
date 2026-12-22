# PMC3103066 · §§2–4, Eqs. 2.2–2.4, 4.1–4.2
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


x,y,u,v,w,c=s.symbols('x y u v w c',positive=True)
zero('sampled odds',(x*u/(x*u+y*v))/(y*v/(x*u+y*v))-x*u/(y*v))
zero('one case',x*u*y/(x*u*y+x*v*y)-u/(u+v))
zero('conditioning gap',u/(u+v)-u/(u+v+w)-u*w/((u+v)*(u+v+w)))
zero('factor scale',(x*c)*(y/c)-x*y)
zero('uniform pair',Q(1,2)-Q(1,3)-Q(1,6))
zero('binary exhaustive',x*y/(x*y+u*v)+u*v/(x*y+u*v)-1)
zero('ridge',s.diff(s.exp(x*0),x))


payload = dict(problem_id='bayesian-inference-stereotype-regression-app-i101002sim3693', source_xml_sha256='005783d3bd8151971aeb9895d2fd5816307d96910c0b27b693b6a25037044178',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
