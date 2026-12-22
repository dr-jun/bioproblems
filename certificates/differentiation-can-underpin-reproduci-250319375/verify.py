# arXiv:2503.19375 · Methods, Cellular Potts Model, Gene regulatory network and morphogens, Reproducibility score · https://arxiv.org/abs/2503.19375
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

x,u,v,m,h,r,z=s.symbols('x u v m h r z',positive=True)
D=R(8,10**7);eta=R(2,1000);dx=R(1,250)
check('length in pixels',s.sqrt(D/eta)/dx,5)
check('normalized neighbor weight',D/dx**2,R(1,20))
check('decay',1-D/dx**2-eta,R(948,1000))
check('opposite sign empty cell',0-D/dx**2,-R(1,20))
check('signal bound',R(24,10000)/eta,R(6,5))
check('pair count',s.binomial(60,2),1770)
check('search count',360*2*25,18000)
check('weighted overlap',1-x/(x+u+v),(u+v)/(x+u+v))
check('weighted loss increment',x/(x+u+v)-(x-r)/(x+u+v+r),r*(2*x+u+v)/((x+u+v)*(x+u+v+r)))
check('area penalty', (m+1-z)**2-(m-z)**2,2*(m-z)+1)

payload = dict(problem_id='differentiation-can-underpin-reproduci-250319375', tool='SymPy', verified=True,
               source_sha256='4e37573cb5e53c9b08753b8cb8eec094e9ee07b570c1b8affb11b2baf4b2265b', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
