# PMC8538555 · MRI Eqs. (1)–(2), Table 2, 100 frames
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


vals=list(map(Q,'32.16 30.23 26.52 25.68 37.29 37.42 32.35 31.98'.split()))
for j in range(4):
    d=vals[j+4]-vals[j]
    test('wave contrast '+str(j),d>0,d)
for j in [0,1,4,5]:
    d=vals[j]-vals[j+2]
    test('viscosity contrast '+str(j),d>0,d)
for j in range(0,8,2):
    d=vals[j+1]-vals[j]
    test('volume contrast '+str(j),(d>0)==(j==4),d)
M,D,a=s.symbols('M D a',positive=True)
zero('scale invariance',100*a*D/(a*M)-100*D/M)
sig=[1]*50+[3]*50
for name,z in [('rise',sig),('fall',sig[::-1])]:
    zero('mean '+name,s.Rational(sum(z),100)-2)
    zero('variance '+name,s.Rational(sum((u-2)**2 for u in z),100)-1)


payload = dict(problem_id='luminal-fluid-motion-inside-eutics13101545', source_xml_sha256='195e64894d8cec746e179559a1e4660c405c56307309b41240049b8529a596c0',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
