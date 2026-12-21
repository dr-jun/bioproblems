# PMC11055880 · Eqs. 2–5, η₀ before Eq. 2 and equilibria following Eq. 5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11055880/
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

u,a,b,c,d,r,q,x,y=s.symbols('u a b c d r q x y',positive=True)
check('printed denominator at t2',1-s.exp(0),0)
check('printed gate after t2',1/(1-2),-1)
check('smooth decreasing alternative',s.diff(1/(1+u),u),-1/(1+u)**2)
check('healthy invasion margin',a/(1+r*b/q)-c,(q*(a-c)-c*r*b)/(q+r*b))
check('reversal witness',3/(1+R(3)*1)-1,-R(1,4))
check('coexistence determinant',s.det(s.Matrix([[-x,-r*x],[-y,-q*y]])),x*y*(q-r))

payload = dict(problem_id='computational-modeling-reveals-key-41540024003704', tool='SymPy', verified=True,
               source_sha256='54f02da69cfe2b92f53a510a877a25254f9138760be175268b3845121cbffe83', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
