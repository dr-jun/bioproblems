# PMC6918870 · Methods, enlargement points PE-M and PE-V, TDR formula, pre/post comparisons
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


d,x,y,z=s.symbols('d x y z',positive=True)
r=1+3/d
zero('isotropic',(d+3)**3/d**3-r**3)
zero('cutoff',s.simplify(r.subs(d,3/(s.real_root(Q(3,2),3)-1))**3-Q(3,2)))
test('size without volume',Q(13,10)<Q(3,2))
test('volume without size',Q(12,10)**3>Q(3,2))
zero('third axis sensitivity',x*y*z/(x*y*y)-z/y)
zero('slope contrast',2*(x*x+y*y)-(x+y)**2-(y-x)**2)
test('two visits singular',sum(q*q for q in [0,1])-sum([0,1])**2==0)
zero('shape change',s.log(x*y*z).expand(log=True)-s.log(x)-s.log(y)-s.log(z))


payload = dict(problem_id='kinetic-growth-activity-enlarging-089thy20190396', source_xml_sha256='1695e389dcaa1f676158bc8edb3ad7880c67bcc7a58a85c700915f61bc2d4d74',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
