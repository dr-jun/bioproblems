# PMC5395089 · Eqs. (1)–(6), HT and Rao–Blackwell sections, Discussion on completeness of Sₙ · https://pmc.ncbi.nlm.nih.gov/articles/PMC5395089/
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

from itertools import product
from collections import defaultdict
p,q=s.symbols('p q')
trials=defaultdict(list)
for seq in product(product(range(2),repeat=2),repeat=2):
 balls=[1,1];weight=s.Integer(1);ht=0;count=[0,0];hits=[0,0]
 for arm,y in seq:
  pi=R(balls[arm],sum(balls))
  weight*=pi
  count[arm]+=1;hits[arm]+=y
  if arm==0:ht+=y/(2*pi)
  balls[arm if y else 1-arm]+=1
 trials[tuple(count+hits)].append((weight,ht))
mass=mean=zero=cov=varH=s.Integer(0)
for (a,b,x,y),obs in trials.items():
 w=sum(t[0] for t in obs)
 rb=sum(t[0]*t[1] for t in obs)/w
 prob=w*p**x*(1-p)**(a-x)*q**y*(1-q)**(b-y)
 H=(s.binomial(2,x) if a==2 else -s.binomial(2,y) if b==2 else 0)/w
 mass+=prob;mean+=rb*prob;zero+=H*prob;cov+=rb*H*prob;varH+=H**2*prob
check('all count strata',len(trials),10)
check('normalization',mass,1)
check('Rao-Blackwell HT',mean,p)
check('nonzero kernel expectation',zero)
check('strict covariance',cov.subs({p:R(1,2),q:R(1,2)}),R(49,48))
check('all assignments positive',min(sum(t[0] for t in obs) for obs in trials.values()),R(1,6))
for n in (1,2,4,8):
 check('binomial cancellation '+str(n),sum(s.binomial(n,j)*p**j*(1-p)**(n-j) for j in range(n+1)),1)
check('RB one responder',(R(1,6)*R(3,2)+R(1,3))/(R(1,6)+R(1,3)),R(7,6))
check('independent covariance sum',R(7,4)/4+R(7,6)/2,R(49,48))

payload = dict(problem_id='unbiased-estimation-response-adaptive-62280215597716', tool='SymPy', verified=True,
               source_sha256='21114cd015691c9077cd0bb458643b15c580b7b099146b488e5b475428766275', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
