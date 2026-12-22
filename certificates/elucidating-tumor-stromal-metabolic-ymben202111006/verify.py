# PMC8818109 · Eqs. (1)–(4), upFBA and gene deletion analysis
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


c,v,s0,s1=s.symbols('c v S0 S1',positive=True)
d=c*(s1/s0-1)
zero('fold to change',c+d-c*s1/s0)
zero('equivalent origin units',d.subs({s0:v*s0,s1:v*s1},simultaneous=True)-d)
zero('per hour',24*(d/24)-d)
A=s.Matrix([[1,1,0],[0,0,1]])
w=s.Matrix([1,-1,0])
test('silent flux',A*w==s.zeros(2,1))
for i in [0,Q(1,3),1]:
    z=s.Matrix([i,1-i,2])
    test('primal '+str(i),A*z==s.Matrix([1,2]))
    zero('attain lower bound '+str(i),sum(abs(x) for x in z)-3)
test('dual feasible',A.T*s.Matrix([1,1])==s.ones(3,1))


payload = dict(problem_id='elucidating-tumor-stromal-metabolic-ymben202111006', source_xml_sha256='d279369959249b02bbdc5ee3ddcd8aa205521b0ff696901c56696e8e7458e5a4',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
