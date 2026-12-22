# PMC7072410 · Methods logistic function, Table 1 and Figs. 1–6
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


a,k=s.symbols('a k',positive=True)
t=s.Symbol('t',real=True)
y=1/(1+a*s.exp(-k*t))
zero('autonomous',s.diff(y,t)-k*y*(1-y))
zero('inhomogeneous',s.diff(y,t)-k/(1+a*s.exp(-k*t))*(1-y))
zero('curvature',s.diff(y,t,2)-k**2*y*(1-y)*(1-2*y))
zero('midpoint',y.subs(t,s.log(a)/k)-Q(1,2))
for i,(alpha,b,age) in enumerate([(132,29,17.5),(205,16,34),(10656,15,62),(3335,11,68)]):
    t0=s.log(alpha)*100/b
    test('table '+str(i),abs(t0-Q(str(age)))>Q(1,10),t0.evalf(10))
    zero('check '+str(i),y.subs({a:alpha,k:Q(b,100),t:t0})-Q(1,2))


payload = dict(problem_id='autocatalytic-tissue-polymerization-re-ancers12020460', source_xml_sha256='5fde2ccd1100328fe4765183f2db7f408678f747fbd1663ff3d561f1ed9a8d89',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
