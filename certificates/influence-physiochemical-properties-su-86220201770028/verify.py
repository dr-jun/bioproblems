# PMC7531508 · Eq. (1), Table 3 and pharmacokinetic analysis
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


fi,cs,ci,d,t,e,o,g,h=s.symbols('F Cs Ci d t e o g h',positive=True)
index=lambda x,y,z:100*(x-y)/(z-y)
zero('common affine retention scale', index(g*t+h,g*o+h,g*e+h)-index(t,o,e))
zero('exposure ratio', (d*fi/cs)/(d/ci)-fi*ci/cs)
zero('absorption-clearance confounding', (g*fi*d)/(g*cs)-fi*d/cs)
zero('countermodel',Q(1,2)/Q(1,4)-1/Q(1,2))
rows=[('1P','1345.5','1294.9',108),('1RE','1513','2176',144),('2P','210','39',25),('2RE','928','564',61),('3P','2088','699',33),('3RE','3200','1816',57)]
for name,iv,sc,f in rows:
 frac=100*Q(sc)/Q(iv)
 test('table 3 exposure '+name, (abs(frac-f)>1)==(name in ['1P','2P']),frac)
zero('3P apparent clearance from mean',1000/Q(699)-Q(1000,699))
test('3P convexity conflict',Q(1000,699)>Q(1,10))
zero('arithmetic and reciprocal gap',(1/cs+1/ci)/2-2/(cs+ci)-(cs-ci)**2/(2*ci*cs*(ci+cs)))


payload = dict(problem_id='influence-physiochemical-properties-su-86220201770028', source_xml_sha256='0aecfe087640a3f1cf86776decb6c0674fef245d2d8604bad0abdd6c2518922d',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
