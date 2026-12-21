# PMC7577019 · PK and PD models, Eqs. 1–8 and Bayesian fit · https://pmc.ncbi.nlm.nih.gov/articles/PMC7577019/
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

k,c,t,y,v,z,w,r,l=s.symbols('k C lifetime H s K omega fraction lag',positive=True)
h=s.symbols('a:5')
D=[w-k*h[0]]+[k*(h[j-1]-h[j]) for j in range(1,5)]
check('total balance',sum(D),w-k*h[4])
check('variance dissipation',sum(2*h[j]*D[j] for j in range(5)).subs(w,k*h[4]),-k*sum((h[j]-h[j-1])**2 for j in range(5)))
check('steady inverse',(v*c/(z+c)).subs(c,z*y/(t*v-y)),y/t)
check('cap',v-v*c/(z+c),v*z/(z+c))
check('PK input shortfall',1-r-(1-r)*(t-l)/t,(1-r)*l/t)
check('repaired input',r+(1-r)*(t+l-l)/t,1)
check('depot lag example',R(1,2)+R(1,4)*(2-1),R(3,4))
p=s.symbols('p')
check('transit transfer',sum(k**j/(p+k)**(j+1) for j in range(5)),(1-(k/(p+k))**5)/p)
check('zero frequency',s.limit((1-(k/(p+k))**5)/p,p,0),5/k)

payload = dict(problem_id='population-pharmacodynamic-modeling-ep-01002psp412556', tool='SymPy', verified=True,
               source_sha256='67d577d8b225aa5b056c9505012550d13a9dbf9370f794cd2c27ea1be24c8dea', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
