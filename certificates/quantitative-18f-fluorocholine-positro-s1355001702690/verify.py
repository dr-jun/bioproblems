# PMC5360745 · Two-tissue tracer flux, Tables 1 and 2, Figs. 4–5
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


ids=[1,3,4,6,7,8,10]
flux=[15,26,14,44,14,70,14]
pat=[12,22,12,40,12,48,12]
suv=[43,70,62,107,29,109,42]
gleason=[7,7,7,7,8,7,7]
def cov(x,y):
    return len(x)*sum(a*b for a,b in zip(x,y))-sum(x)*sum(y)
def r2(x,y):
    return Q(cov(x,y)**2,cov(x,x)*cov(y,y))
test('flux Patlak r squared',r2(flux,pat)>Q(9,10),r2(flux,pat))
test('flux SUV r squared',r2(flux,suv)>Q(1,2),r2(flux,suv))
test('grade conflict',cov(gleason,flux)<0,cov(gleason,flux))
test('equal flux distinct grade',flux[2]==flux[4] and gleason[2]!=gleason[4])
test('same slope distinct grade',pat[2]==pat[4] and gleason[2]!=gleason[4])
for name,x,y in [('flux',flux,[10,4,8,17,14,None,8]),('slope',pat,[8,3,5,12,11,None,6]),('SUV',suv,[29,14,30,37,28,None,23])]:
    z=[a-b for a,b in zip(x,y) if b is not None]
    test(name+' within subject',min(z)>=0 and len(z)==6,z)
test('no ties sign probability',2*Q(1,2)**6==Q(1,32))
test('flux sign excluding tie',2*Q(1,2)**5==Q(1,16))


payload = dict(problem_id='quantitative-18f-fluorocholine-positro-s1355001702690', source_xml_sha256='7e7e3492efad8461172048a3d4e272bb6c30a43092dda4754a209c3dc378b1dc',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
