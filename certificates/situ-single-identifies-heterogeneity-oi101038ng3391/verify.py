# PMC4589505 · Diversity index calculation, Analysis of changes in diversity and Inferring temporal ordering · https://pmc.ncbi.nlm.nih.gov/articles/PMC4589505/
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

p,a,b,h,k,n,m,r,t=s.symbols('p a b h k n m r t',positive=True)
q=b+(a-b)*p
check('sensitivity and false positives',(q-b)/(a-b),p)
check('two perfect independent cells',1-(1-p)**2,2*p-p**2)
check('heterogeneous sampling',(1-(a+b)/2)**2-(1-a)*(1-b),(a-b)**2/4)
for j in [1,2,5,12]:
 check('single marked cell '+str(j),s.binomial(22-1,j)/s.binomial(22,j),1-R(j,22))
check('uniform binary signed product',-(-s.log(2))**2,-s.log(2)**2)
check('weighted index',(n*h+m*h)/(m+n),h)
check('timing inversion',s.expand_log(s.log(n*s.exp(r*t)/n),force=True)/r,t)

payload = dict(problem_id='situ-single-identifies-heterogeneity-oi101038ng3391', tool='SymPy', verified=True,
               source_sha256='88757035cdbc5506581f4d147f0940c370be09daeaeb84a05d2b76cdd3396d8e', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
