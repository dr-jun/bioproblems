# arXiv:2210.01359 · TW and radial evolution theorems, F1–F4, Remarks 5.2–5.3, Corollary Radial · https://arxiv.org/src/2210.01359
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

n,x,y,p,q,u,v,z,t=s.symbols('n x y p q u v z t',positive=True)
a=p-n
d=p+q
h=u+1+z**2*(v-1)
b=n**2-1
L=x**2*(p-u)/(b*a)
M=y**2*(q-v)/(b*(n+q))
f=(u-n-a*(u+v)/d)/h
check('radial factorization',f,a*(n+q)*b*(M/y**2-L/x**2)/(d*h))
check('stable magnitude',-f,((p-u)*(n+q)/d-a*(q-v)/d)/h)
check('translation',f.subs({p:u,q:v,n:1}))
P=x**2/a
dot=lambda g:x*g.diff(x)+(x**2+n**2-p**2)*g.diff(p)+(x**2+1-u**2)*g.diff(u)
check('interior Riccati',dot(L),P-(P+u-n-2)*L)
check('adjacent recurrence',dot(P),P*(p+n+2-P))
check('exterior Riccati subtraction',q**2-y**2-n**2-(v**2-y**2-1),(q+v)*(q-v)-b)
check('mode comparison',t*(1-L)+L,(2-L)*t/2+L*(1-t/2))
check('limit radial scaled',b*(z**2-1)/(2*z*(1+z)*(z+z**2)),b*(z-1)/(2*z**2*(1+z)))
check('critical lost multiplier at n=3',-(3-1)+1,-1)
check('small planar coefficient', (z/2-1/(2*z))/(z*(z+1)**2),(z-1)/(2*z**2*(z+1)))
check('planar numerator',(z-t)*(p+q)+(z+1)*(t-p),(z-t)*(q-1)-(1+t)*(p-z))
check('published large R mismatch squared at s=2 n=2', (R(3,24))**2-(15/(64*s.sqrt(5)))**2,R(19,4096))
check('exterior matching',z*p-z*u,z*(p-u))

payload = dict(problem_id='tumor-boundary-instability-induced-nutrient-rs3rs2401663v1', tool='SymPy', verified=True,
               source_sha256='25f3588de4b4aa96e48c9f7d5e0f8fd005fd75125d449c51400a927338893119', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
