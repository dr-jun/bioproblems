# PMC13010473 · Assumptions 1–2, equations (1)–(5), Theorems 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13010473/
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

e,h,p,q,m,r,t,u,x,a,b=s.symbols('e h p q m r t u x a b')
D=h*p*(m-r)/q+r*e-e*m
check('orthogonality remainder',D,(h*p-e*q)*(m-r)/q)
check('regression branch',D.subs(r,m))
check('all survival models correct',D.subs({h:e,q:p}))
check('target arm probability alone is insufficient',D.subs({h:R(2,5),e:R(1,5),q:R(3,4),p:R(3,4),m:1,r:0}),R(1,5))
check('zero gradient',s.diff(D.subs({h:e+x*a,q:p+x*b,r:m+x*t}),x).subs(x,0))
check('ratio differential',s.diff((e*m+x*u)/(e+x*t),x).subs(x,0),(u-m*t)/e)
for J in [2,3,6]:
 P=[0]+[R(i,J+1) for i in range(1,J+1)]+[1]
 for z in range(1,J+1):
  check('nested '+str(J)+' '+str(z),sum(P[J-g+1]-P[J-g] for g in range(J-z+1,J+1)),P[z])

payload = dict(problem_id='doubly-robust-estimation-sensitivity-101002sim70297', tool='SymPy', verified=True,
               source_sha256='790224a80200157b0c5fcfdc3ab8e5dac99c8b65fd906b38520f978a9a24f699', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
