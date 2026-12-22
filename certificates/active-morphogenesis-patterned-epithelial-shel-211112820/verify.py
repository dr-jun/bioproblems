# 2111.12820 · Isotropic state on a sphere, qₙ and stability inequality, Discussion · https://arxiv.org/src/2111.12820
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

x,n,r,l=s.symbols('x n r l',positive=True)
for m in range(2,10):
 f=(1-x*x)*s.diff(s.legendre(m,x),x,2)
 op=(1-x*x)*s.diff(f,x,2)-2*x*s.diff(f,x)-4*x*x*f/(1-x*x)
 check('regular mode '+str(m),op,(4-m*(m+1))*f)
check('factorization',n*(n+1)-6,(n-2)*(n+3))
check('neutral quadrupole',2-r**2/(2*(r/2)**2))
check('next mode gap',3*4-6,6)
check('threshold factor',2*l*l*(2-r*r/(2*l*l)),(2*l-r)*(2*l+r))

payload = dict(problem_id='active-morphogenesis-patterned-epithelial-shel-211112820', tool='SymPy', verified=True,
               source_sha256='d546986670568504150b770fd8aa9f66bb62cf425af23b6c78deee0cb8228767', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
