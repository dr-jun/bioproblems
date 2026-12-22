# PMC8766907 · Quantification of synchrony, instantaneous phase and Z statistic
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


a,b=s.symbols('a b',real=True)
zero('phasor sum square',s.trigsimp((s.cos(a)+s.cos(b))**2+(s.sin(a)+s.sin(b))**2-2-2*s.cos(a-b)))
for n in [2,3,4,6]:
    zero('balanced phase '+str(n),s.expand_complex(sum(s.exp(2*s.I*s.pi*j/n) for j in range(n))))
    zero('corrected synchronous '+str(n),sum(Q(1,n) for j in range(n))-1)
    test('literal sum '+str(n),sum(1 for j in range(n))>1,n)
zero('rotation',s.exp(s.I*a)*s.exp(-s.I*a)-1)


payload = dict(problem_id='computational-modeling-aberrant-electr-yjmcc202108011', source_xml_sha256='3e25801bb4de2b2a211aa224ed26914567c0e7af93362096833b5bd8e7a19219',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
