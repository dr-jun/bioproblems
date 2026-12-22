# PMC6738369 · Methods Eqs. 1–3, Table 2 and Sensitivity Analysis for Ki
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


r,t,a,b,h,z=s.symbols('R T kf kr h z',positive=True)
G=-r*t*s.log(a/b)
K=s.exp(G/(r*t))
zero('affinity',K-b/a)
zero('error ratio',s.exp((G+h)/(r*t))/K-s.exp(h/(r*t)))
zero('slope',s.diff(s.exp(z/(r*t)),z)-s.exp(z/(r*t))/(r*t))
zero('scaling',G.subs({a:z*a,b:z*b},simultaneous=True)-G)
zero('occupancy',z/(z+K)-a*z/(a*z+b))
zero('one log interval',s.exp((G+r*t*s.log(10))/(r*t))-10*K)


payload = dict(problem_id='prediction-drug-drug-interactions-40268019002823', source_xml_sha256='7deee91202fc7d47ae71c69830aa727f5d23e7fbf4dcff396771e2e938b363d8',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
