# PMC12794529 · Eqs. 1–4 and simulations · https://pmc.ncbi.nlm.nih.gov/articles/PMC12794529/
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

C,Q,V,U,w,t,p=s.symbols('C Q V U w t p',positive=True)
def matrix(c,q,v,u):
    return s.Matrix([[-(c+q)/v,q/u],[q/v,-q/u]])
A=matrix(C,Q,V,U)
B=matrix(C*w**3,Q*w**3,V*w**4,U*w**4)
for i,x in enumerate(B-A/w):
    check('dilation entry '+str(i),x)
check('determinant',A.det(),C*Q/(V*U))
check('eigenvalue gap',A.trace()**2-4*A.det(),((C+Q)/V-Q/U)**2+4*Q**2/(V*U))
X=(p*s.eye(2)-A).inv()[0,0]/V
Y=(p*s.eye(2)-B).inv()[0,0]/(V*w**4)
check('Laplace transfer',Y,X.subs(p,w*p)/w**3)
check('integral unit impulse',X.subs(p,0),1/C)
check('scaled integral',Y.subs(p,0),1/(C*w**3))
check('first moment',-X.diff(p).subs(p,0),(V+U)/C**2)
check('mass balance',sum(A[:,0]),-C/V)
check('exchange cancels',sum(A[:,1]))
check('weight exponent difference',1-R('0.75'),R(1,4))

payload = dict(problem_id='tranexamic-acid-dosing-pediatric-101111trf70047', tool='SymPy', verified=True,
               source_sha256='8465ea327ad58050e765ea79a98692b231c77ad2008eea9c86eff3f75d735d1b', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
