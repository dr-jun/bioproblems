# PMC9523412 · Computational model, speed update and Fig. 5A,D · https://pmc.ncbi.nlm.nih.gov/articles/PMC9523412/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

p,c,v,x,a=s.symbols('p c v x a')
for n in (0,1,4,10,60):
 y=v
 for j in range(1,n+1):y=p*y+(1-p)*(c+a*j)
 check('ramp '+str(n),y,c+(v-c)*p**n+a*(n-p*(1-p**n)/(1-p)))
check('retained memory at one',s.limit(10-p*(1-p**10)/(1-p),p,1))
check('reversal step 3',2*R(4,5)**3-1,R(3,125))
check('reversal step 4',2*R(4,5)**4-1,-R(113,625))
check('forward threshold',1/s.sqrt(1+3),R(1,2))
check('reverse threshold',-1/s.sqrt(1+3),-R(1,2))
check('equal speed collision',p*v+(1-p)*(c+x)-(p*v+(1-p)*((c+a)+(x-a))))

payload = dict(problem_id='propagation-dynamics-electrotactic-mot-isci2022105136', tool='SymPy', verified=True,
               source_sha256='2177863fb9e3b7541ae9a48145d5ecdb4fe7ae66275516df8c855de2e9444a38', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
