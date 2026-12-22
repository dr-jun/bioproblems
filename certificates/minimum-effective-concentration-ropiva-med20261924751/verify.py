# PMC13493499 · Primary outcome, Statistical analysis, Tables 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13493499/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, expected=0):
    difference = s.factor(value - expected)
    if difference != 0:
        raise AssertionError((name, difference))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

import itertools
ns=[1,3,19,25,4]
ys=[0,0,17,24,4]
p=[R(y,n) for y,n in zip(ys,ns)]
check('count',sum(ns),52)
check('responses',sum(ys),45)
check('violations',sum(1 for x,y in zip(p,p[1:]) if x>y),0)
for target,level in [(R(1,2),20),(R(9,10),25)]:
    check('first level '+str(target),10+5*next(i for i,q in enumerate(p) if q>=target),level)
x,n,y=s.symbols('x n y')
check('least squares certificate',y*(1-x)**2+(n-y)*x**2-(y-y*y/n),n*(x-y/n)**2)
check('weakness risk ratio',R(11,29)/R(1,23),R(253,29))
check('weakness odds ratio',R(11,18)/R(1,22),R(121,9))
check('strict difference at 0.20',R(9,10)-p[2],R(1,190))

payload = dict(problem_id='minimum-effective-concentration-ropiva-med20261924751', tool='SymPy', verified=True,
               source_sha256='bad29e1417af0a3ea5637526aaa3d12b88966c53d0ca9ab2fe0b2403b423816c', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
