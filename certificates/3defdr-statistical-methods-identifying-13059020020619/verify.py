# PMC7496221 · 3DeFDR-5C, Fig. 2–4, Eqs. (1)–(7), Methods variance estimation · https://pmc.ncbi.nlm.nih.gov/articles/PMC7496221/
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

mu,A,V,r,p=s.symbols('mu A V r p',positive=True)
b=(A*mu**2+mu+V)/2
check('overdispersion margin',b-mu,(A*mu**2+V-mu)/2)
check('constant replicates',b.subs({mu:1,A:R(1,4),V:0}),R(5,8))
check('negative formal size',(mu**2/(b-mu)).subs({mu:1,A:R(1,4),V:0}),-R(8,3))
check('NB variance minus mean',r*(1-p)/p**2-r*(1-p)/p,r*(1-p)**2/p**2)
P=mu/b
K=mu**2/(b-mu)
check('interior mean',K*(1-P)/P,mu)
check('interior variance',K*(1-P)/P**2,b)
check('adjusted feasible mean',K.subs({A:2,V:0,mu:1}),2)
check('simulated to observed ratio can rise',R(1,2)-R(2,10),R(3,10))

payload = dict(problem_id='3defdr-statistical-methods-identifying-13059020020619', tool='SymPy', verified=True,
               source_sha256='b6f267b57d783a601a23df321439d063f18ed780388c3da4d61ff2ec9d31cf3e', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
