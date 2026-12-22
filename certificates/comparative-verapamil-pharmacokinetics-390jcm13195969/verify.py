# PMC11477534 · §§3.1–3.3, Fig. 2, Table 2, Nernst–Noyes–Whitney equation in Discussion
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


C,S,D,V,d,t,z,k,c,h=s.symbols('C S D V d t z k c h',positive=True)
F=D*S*(c-C)/(V*d)
zero('area derivative',s.diff(F,S)-D*(c-C)/(V*d))
zero('saturation',F.subs(C,c))
A=s.Function('A')(t)
Y=c-(c-z)*s.exp(-D*A/(V*d))
zero('integrated area solution',s.diff(Y,t)-F.subs({C:Y,S:s.diff(A,t)}))
for name,base,susp,crush,lo,hi in [('AUC',11621,15508,20815,133,179),('peak',2647,3983,4534,150,171)]:
    for form,n,m in [('suspended',susp,lo),('crushed',crush,hi)]:
        test(name+' '+form,m<100*Q(n,base)<m+1,Q(n,base))
test('2 min release',Q(8148,3957)>2)
test('15 min suspension',Q(7011,3957)>1)
test('post hoc AUC',15<50<184 and 304>50)
test('post hoc peak',19<50<116 and 535>50)
zero('full absorbed exposure independent of rate', s.integrate(z*h/(h-k)*(s.exp(-k*t)-s.exp(-h*t)),(t,0,s.oo))-z/k)


payload = dict(problem_id='comparative-verapamil-pharmacokinetics-390jcm13195969', source_xml_sha256='461002dc8092f280d3f8b64b2ca7a6e3f8de8a4948fcad1f0469d4e9e17a4bc7',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
