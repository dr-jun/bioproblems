# PMC3533373 · Eq. (1), MCBE tail normalization and Eqs. (2)–(3)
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


x,k,v,K,a=s.symbols('s k v K a',positive=True)
H=v+K/(x+k)
zero('factorization',H-v*(x+k+K/v)/(x+k))
zero('scale invariance',a*(v/a+(K/a)/(x+k))-H)
hs=[Q(1,10)*(x+2)/(x+1),Q(1,5)*(x+4)/(x+3),Q(3,10)*(x+6)/(x+5)]
for i,h in enumerate(hs):
    ratios=[s.fraction(s.cancel(h/u)) for u in hs if u!=h]
    for b in [0,1]:
        poly=s.gcd(ratios[0][b],ratios[1][b])
        zero('shared factor '+str((i,b)),s.Poly(poly,x).monic().as_expr()-(x+2*i+2-b))
for i,w in enumerate([Q(1,4),Q(1,3),Q(1,2)]):
    zero('shared transfer ambiguity '+str(i),w*(x+2)/(x+1)/(x+2)-w*(x+3)/(x+1)/(x+3))
test('smaller SSE can lose MAD',3**2>3*1**2 and sorted([0,0,3])[1]<sorted([1,1,1])[1])


payload = dict(problem_id='model-constrained-monte-carlo-03191555516012', source_xml_sha256='bfd48b8d2829cf7936e1601d295c0795f54ba2708ebeb781c22548e2fad324bc',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
