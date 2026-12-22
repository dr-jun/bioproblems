# PMC4263690 · §§3.2–3.7 (2)–(9), especially §3.3 following (5) and §3.6 theorem · https://pmc.ncbi.nlm.nih.gov/articles/PMC4263690/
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

from math import comb
# The selection probability is at least 1 minus the two bad marginal tails.
def mass(n, a, b):
    return [comb(n,j)*a**j*(b-a)**(n-j) for j in range(n+1)]
p=mass(1000,1,2)
r=mass(1000,4,5)
bad=R(sum(p[601:]),2**1000)+R(sum(r[:700]),5**1000)
raw=R(sum(p[:472]),2**1000)
check('bad history below one in a thousand',s.sign(R(1,1000)-bad),1)
check('selected upper stratum weight lower',s.sign(raw-bad-R(7,200)),1)
check('selected upper stratum weight upper',s.sign(R(9,250)-raw/(1-bad)),1)
check('retention sufficient at 70 and 60 percent',s.sign(R(1,10)-2*s.sqrt(R(1,2000))-R(1,100)),1)
# Rational bounds for exp, pi via alternating arctan series (Machin).
def expbounds(x,n=24):
    v=sum(x**j/s.factorial(j) for j in range(n+1))
    return v,v+x**(n+1)/s.factorial(n+1)/(1-x/(n+2))
def atan(x,n):
    return sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n))
pl=16*atan(R(1,5),8)-4*atan(R(1,239),9)
pu=16*atan(R(1,5),9)-4*atan(R(1,239),8)
check('pi enclosure lower',s.sign(pl-R(314,100)),1)
check('pi enclosure upper',s.sign(R(315,100)-pu),1)
for x,b,side in [(s.Integer(2),R(1,20),-1),(s.Integer(2),R(11,200),1),(R(37,10),R(37,10000),1),(R(5,4),R(1,4),1)]:
    lo,hi=expbounds(x*x/2)
    test=2*(pl*lo**2 if side==1 else pu*hi**2)*b**2-1
    check('density '+str(x)+' bound '+str(b),s.sign(test),side)
check('nominal scale upper',R(1,1000)+R(9,250)/2,R(19,1000))
check('true scale lower',R(7,200)*R(4,5),R(7,250))
check('variance', (R(1,20)*R(19,20)+R(3,20)*R(17,20))/200,R(7,8000))
# Exact rejection for high margin .198 and z=2 at the boundary null.
n=200
t=mass(n,1,20)
r=mass(n,3,20)
pr=sum(t[i]*r[j] for i in range(n+1) for j in range(n+1)
       if 500*(i-j)+99*n>=0 and n*(500*(i-j)+99*n)**2 >=
       4*500**2*(i*(n-i)+j*(n-j)))
check('binary high-margin rejection exceeds 4/5',s.sign(R(pr,20**(2*n))-R(4,5)),1)
u,v,x,y=s.symbols('u v x y',positive=True)
V=s.Matrix([[u+v,-v],[-v,v]])
B=s.Matrix([x-y,y])
check('Eq 9 covariance',V.det(),u*v)
check('Eq 9 diagonalization',(B.T*V.inv()*B)[0],x*x/u+y*y/v)

payload = dict(problem_id='robustness-noninferiority-clinical-tri-34062014923738', tool='SymPy', verified=True,
               source_sha256='34453cbd8c6c8a9e3f54febdd7d256bb89aecd54f449de2d349446f463b16f9a', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
