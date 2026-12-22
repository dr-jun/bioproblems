# PMC4602157 · TO-DAG algorithm, steps 2–5 and Fig. S10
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


p,q,j,t,k=s.symbols('p q j t k',positive=True)
zero('weight reversal',j/p/(p+q)-j/q/(p+q)-j*(q-p)/(p*q*(p+q)))
zero('four cell sum',j+(p-j)+(q-j)+(1-p-q+j)-1)
zero('normalization',(j/p)*p-j)
zero('waiting survival',s.integrate(k*s.exp(-k*t),(t,0,s.oo))-1)
zero('waiting mean',s.integrate(k*t*s.exp(-k*t),(t,0,s.oo))-1/k)
zero('memoryless',s.exp(-k*(p+q))/s.exp(-k*p)-s.exp(-k*q))
zero('score polynomial',(j/p-q)**2-k**2*q*(1-q)/t-((1+k**2/t)*q**2-(2*j/p+k**2/t)*q+(j/p)**2))
test('different orders same table', [Q(1,4),Q(1,4),Q(1,8),Q(3,8)]==[Q(1,4),Q(1,2)-Q(1,4),Q(3,8)-Q(1,4),1-Q(1,2)-Q(3,8)+Q(1,4)])
test('conditional vs joint',Q(1,4)/Q(1,2)==Q(1,2))


payload = dict(problem_id='defining-order-timing-mutations-during-fgene201500309', source_xml_sha256='a8d5f1e2c3eb4dd2799c832e0b46f04627b3a6924d9f138f9e06d49538370403',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
