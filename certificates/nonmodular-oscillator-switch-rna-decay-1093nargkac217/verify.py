# PMC9023291 · Eq. (1), Fig. 2 and Fig. 7A, MMI1 and essentiality test · https://pmc.ncbi.nlm.nih.gov/articles/PMC9023291/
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

x,y,z,r,k,p,q,g,h,u=s.symbols('x y z r k p q g h u',positive=True)
b=k*y;a=k*x;c=h+p+q
J=s.Matrix([[-1-b,-a,h+q],[-b,-g-a,h+p],[b,a,-c]])
poly=J.charpoly().all_coeffs()
assert all(t>0 for e in poly+[poly[1]*poly[2]-poly[3]] for t in s.Poly(s.expand(e),x,y,k,p,q,g,h).coeffs())
check('determinant',-J.det(),g*c+a*q+b*g*p)
C=s.Matrix([[-1-b-g-a,h+p,-h-q],[a,-1-b-c,-a],[-b,-b,-g-a-c]])
for i,v in enumerate([-1-g,-1-q,-g-p]):
 check('second compound column '+str(i),C[i,i]+sum(abs(C[l,i]) for l in range(3) if l!=i),v)
H=k*(r-p*z)*(1-q*z)-c*g*z
check('zero endpoint',H.subs(z,0),k*r)
check('first endpoint',H.subs(z,r/p),-c*g*r/p)
check('second endpoint',H.subs(z,1/q),-c*g/q)
check('decreasing balance',-H.diff(z),k*p*(1-q*z)+k*q*(r-p*z)+c*g)
check('aggregate R',r-k*x*y+(h+q)*z-x+k*x*y-c*z,r-x-p*z)
check('aggregate r',1-k*x*y+(h+p)*z-g*y+k*x*y-c*z,1-g*y-q*z)

payload = dict(problem_id='nonmodular-oscillator-switch-rna-decay-1093nargkac217', tool='SymPy', verified=True,
               source_sha256='864b7eceb0e9b665a81f0b0ff2a72a9fdf7d207c9384048930d7ce5cb0cb6647', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
