# PMC10691101 · IS and UEM definitions, Fig. 1, Theorems 1–4, Eqs. 1–16 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10691101/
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
a,b,g=s.symbols('alpha beta gamma')
def ch(x,y):return s.prod(((1-a,a),(b,1-b))[i][j] for i,j in zip(x,y))
u=(1,1,0,0);v=(1,0,1,0)
def rev(q):return tuple(1-c for c in q)
for x in product((0,1),repeat=4):
 q=(ch(x,u)+ch(x,rev(u))-ch(x,v)-ch(x,rev(v)))*(1-g)**4
 check('quartet '+str(x),q,(1-g)**4*(1-a-b)**2*(int(x in (u,rev(u)))-int(x in (v,rev(v)))))
u=u[:3];v=v[:3]
for x in product((0,1),repeat=3):
 y=tuple(rev(u));z=tuple(rev(v))
 check('triplet '+str(x),ch(x,u)-ch(x,v),(1-a-b)*((1-b)*(int(x==u)-int(x==v))-a*(int(x==y)-int(x==z))))
h=sum((ch(x,u)-ch(x,v))/4 for x in [u,(1,0,0),(0,1,0),(0,0,1)])
check('positive equal terminals reversed',h.subs({a:R(3,4),b:R(1,2)}),-R(1,32))
check('zero false positives',h.subs(a,0),(1-b)**2/4)

payload = dict(problem_id='quartets-enable-statistically-consiste-1301502300248w', tool='SymPy', verified=True,
               source_sha256='3f0808f2fa6ce942fb994ec85ad75283784aad7a74efa920fa908ec497575d93', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
