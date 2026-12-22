# PMC8790337 · Discussion, poroelastic relaxation time and Darcy speed · https://pmc.ncbi.nlm.nih.gov/articles/PMC8790337/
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

r,a,f,k,p,u=s.symbols('r a f k p u',positive=True)
tau=f*(r-a)**3/(a*k*p)
v=k*p/r
L=s.cancel(v*tau)
check('length',L,f*(r-a)**3/(a*r))
check('pressure scaling',tau.subs(p,u*p)*u,tau)
check('radius derivative',s.diff(L,a),-f*(r-a)**2*(r+2*a)/(a**2*r))
check('dimensionless',s.cancel((L/r).subs(a,u*r)),f*(1-u)**3/u)
q={r:R('1.2'),a:R('0.23'),f:1,k:R('8.4e-8'),p:67000}
for n,z,lo,hi in [('time',tau,705,706),('velocity',v,R('.00468'),R('.00470')),('distance',L,R('3.30'),R('3.31'))]:
 val=z.subs(q);assert lo<val<hi
 check(n,int(bool(lo<val<hi)),1)
check('crossing',s.Poly((1-u)**3-u,u).count_roots(R('.3176'),R('.3177')),1)
check('boundary',L.subs(a,r))

payload = dict(problem_id='application-organotypic-ocular-perfusi-98rsif20210734', tool='SymPy', verified=True,
               source_sha256='02c52332efa67fcd746249538a497f1adb99b84770dedb45a418e55a351426dc', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
