# PMC4577840 · Quantification of intrathymic niches and Statistical analysis, missing-tag simulation · https://pmc-oa-opendata.s3.amazonaws.com/PMC4577840.1/PMC4577840.1.xml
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
from math import comb
p,q,n=s.symbols("p q n")
check("one extra site",(1-p)**3-(1-p)**4,p*(1-p)**3)
check("two-tag covariance, one site",1-p-q-(1-p)*(1-q),-p*q)
weights=(R(1,2),R(1,3),R(1,6))
for m in range(1,6):
 h=[0]*4
 for z in itertools.product(range(3),repeat=m):
  h[3-len(set(z))]+=s.prod(weights[i] for i in z)
 for j in range(4):
  U=sum((1-sum(weights[i] for i in a))**m for a in itertools.combinations(range(3),j))
  check('missing binomial moment '+str((m,j)),sum(comb(i,j)*h[i] for i in range(j,4)),U)
 check('mean absent '+str(m),sum(i*h[i] for i in range(4)),sum((1-t)**m for t in weights))
check("delete-d subsets",s.binomial(7,2),21)

payload = dict(problem_id='multicongenic-fate-mapping-quantificat-084jem20142143', tool='SymPy', verified=True,
               source_sha256='6981e72208172556e65f89402da190cd56a13e2535083cd9409f5ad0a3101af9', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
