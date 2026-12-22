# PMC13314683 · Pharmacokinetic modelling, 1T2k, 2T4k, 2T3k and Tables 2–3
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


K,b,c,d,p,x=s.symbols('K b c d p x',positive=True)
V=K/b*(1+c/d)
I=K*c/(b+c)
zero('volume split',V-K/b-K*c/(b*d))
zero('volume ratio', (V-K/b)/(K/b)-c/d)
zero('volume ambiguity',V.subs({c:c*p,d:d*p},simultaneous=True)-V)
zero('irreversible ratio',I/(K-I)-c/b)
zero('influx ambiguity',I.subs({b:b*p,c:c*p},simultaneous=True)-I)
zero('no binding volume',V.subs(c,0)-K/b)
zero('no binding influx',I.subs(c,0))
test('singular reversible limit',s.limit(V,d,0,dir='+')==s.oo)
zero('constant VT family',V.subs({K:2*x,b:x,c:x,d:x})-4)
zero('constant Ki family',I.subs({K:2,b:x,c:x})-1)
zero('RSE threshold',100*Q(1,4)-25)


payload = dict(problem_id='kinetic-modelling-ga-ga-00259026079062', source_xml_sha256='d536dedbb7138f4428a481c12092e9403a9f1af91e3cadfc74138206e29c9fbd',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
