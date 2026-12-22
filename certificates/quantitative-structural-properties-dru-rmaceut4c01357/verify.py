# PMC12326358 · Eqs. (1)–(3), Tables 1–3, cannulated and intact animals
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


L=list(map(Q,'2.6 2 1.9 0.24 13 4.6 9.9 3.7'.split()))
P=list(map(Q,'21 1.9 17 0.24 16 2 20 1.6'.split()))
F=list(map(Q,'24 4 19 0.5 29 6.6 29 5.3'.split()))
R=[13,50,13,51,47,63,36,69]
for j,name in enumerate(('CBD','CBG','CBC','CBN')):
    i=2*j
    test(name+' absolute',L[i]>L[i+1],L[i]-L[i+1])
    test(name+' reported share',R[i]<R[i+1],R[i]-R[i+1])
    test(name+' pooled share',L[i]*P[i+1]<L[i+1]*P[i],L[i]/(P[i]+L[i]))
    for k in [i,i+1]:
        test('mass gap '+str(k),abs(P[k]+L[k]-F[k])<1,P[k]+L[k]-F[k])
zero('mean of shares',Q(1,2)*(Q(1,2)+Q(1,8))-Q(5,16))
zero('pooled',Q(2,10)-Q(1,5))


payload = dict(problem_id='quantitative-structural-properties-dru-rmaceut4c01357', source_xml_sha256='9a9686e7990a03c670829e43f257687f075f1990ccb83ab4bf7f8888fd69be7b',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
