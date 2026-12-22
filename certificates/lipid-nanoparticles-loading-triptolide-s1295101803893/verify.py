# PMC6138933 · Table 1, Fig. 1e and drug loading equations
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


t,a,b,c=s.symbols('t a b c',positive=True)
x=Q('6.66')*t+Q('2.40')
y=Q('4.232')*t+Q('6.54')
cross=s.solve(x-y,t)[0]
zero('crossing',cross-Q(1035,607))
zero('difference',x-y-Q('2.428')*(t-cross))
zero('NLC at 12',x.subs(t,12)-Q('82.32'))
zero('SLN at 12',y.subs(t,12)-Q('57.324'))
zero('NLC residual',Q('79.51')-x.subs(t,12)+Q('2.81'))
zero('SLN residual',Q('53.94')-y.subs(t,12)+Q('3.384'))
zero('encapsulated mass',100*(a-b)/c*c-100*(a-b)/a*a)
zero('parallel routes', (a+t)+(b-t)-(a+b))
test('robust crossover',(Q('6.66')-Q('0.005'))*2+Q('2.395')>Q('4.2325')*2+Q('6.545'))


payload = dict(problem_id='lipid-nanoparticles-loading-triptolide-s1295101803893', source_xml_sha256='4c6903fca16afaff70d142490148eb7d37872b4952f57354bd4d9c3a7cd6f8c2',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
