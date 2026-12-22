# arXiv:1911.12430 · Causal PH model, Assumptions 1–3, partial score, Theorems 1–2 and Supplement S1 · https://arxiv.org/abs/1911.12430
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

t,p,b,a,c=s.symbols('t p b a c',positive=True)
# Time since the first possible failure, scaled to (0,1)
f=2*(1-t)
check('mass in second world',s.integrate(f,(t,0,1)),1)
check('survival in second world',1-s.integrate(f,(t,0,c)),(1-c)**2)
check('hazard ratio',f/(1-t)**2/(1/(1-t)),2)
for j,(density,stay) in enumerate([(1,f/4),(f,R(1,4))]):
    other=(R(1,4)-p*stay)/(1-p)
    check(f'potential independent censoring {j}',p*stay+(1-p)*other,R(1,4))
    check(f'uncensored joint density {j}',p*density*stay,p*f/4)
    check(f'early censoring mass {j}',s.integrate(p*density*(1-stay),(t,0,1)),3*p/4)
    check(f'survivor mass {j}',s.integrate(density*stay,(t,c,1)),(1-c)**2/4)
q=a*s.exp(b)/(c+a*s.exp(b))
check('correct normalized score derivative',s.diff(1-q,b),-q*(1-q))
check('reciprocal is not the risk fraction',1/q-q,(1-q**2)/q)
check('matched contrast with equal true hazards',f/4*(1-t)-(1-t)**2/4,(1-t)**2/4)
check('matched contrast at ratio two',f/4*(1-t)-2*(1-t)**2/4)
check('bias contrast from wrong weights',R(2,3)-R(1,2),R(1,6))

payload = dict(problem_id='propensity-score-matching-estimating-101002sim10103', tool='SymPy', verified=True,
               source_sha256='df3f15de1ec270313194221d6ec5d3be7731993476f5d4f96972cf4f65f95c1a', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
