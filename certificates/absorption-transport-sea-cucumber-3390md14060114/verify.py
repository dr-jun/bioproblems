# PMC4926073 · Eqs. (1)–(2), Tables 6 & 8, Figs. 5–8, Discussion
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


f, a, c, r, l, x, q = s.symbols('f a c r l x q', positive=True)
zero('flux inverse', (f/(a*c))*a*c-f)
zero('outlet inversion', s.exp(-2*s.pi*r*l*(-q*s.log(x)/(2*s.pi*r*l))/q)-x)
zero('mL/min to cubic cm/s', Q('0.2')/60-Q(1,300))
for key, ab, ba, printed in [('alone',396,538,136), ('inhibitor',404,533,132)]:
    test(key, abs(Q(ba,ab)-Q(printed,100)) < Q(1,200), Q(ba,ab))
test('perfused ratio', 9 < Q(2500,267) < 10, Q(2500,267))
test('marker ratio', Q(396,48)>8)
test('lower bound over detection cap', Q(396,83)>4)
test('bioavailability from displayed AUC', Q(56,100)<Q(927,1643)<Q(57,100), Q(927,1643))
test('two-decimal rounding cannot yield 59%', Q(1855,3285)<Q(585,1000))


payload = dict(problem_id='absorption-transport-sea-cucumber-3390md14060114', source_xml_sha256='07915fef60c3c45850bf3e509d9d58cf613958dcaee104fce3c6fbda4ad64dea',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
