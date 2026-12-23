# PMC8125381 · §§2.2, 3, Figs S3–S4 (cancers-13-02239-s001.zip, SHA256 98433fe85bf1710ab53f959d1908d446a32f828cd059f79cb6ebf2be4e6ec54e) · https://pmc.ncbi.nlm.nih.gov/articles/PMC8125381/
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

def asint(x):
    return int(bool(x))

a,b,l,x,y,A,K,m,u,v,C = s.symbols('a b l x y A K m u v C',positive=True)
f=a*x*(A-x-y)
g=b*y*(1-l*x-y)
V=l*x*x/2+l*x*y+y*y/2-l*A*x-y
check('Lyapunov dissipation',s.diff(V,x)*f+s.diff(V,y)*g+l*a*x*(A-x-y)**2+b*y*(1-l*x-y)**2)
check('relative growth identity',g/(b*y)-l*f/(a*x)-(1-l*A+(l-1)*y))
check('carrying boundary', (f+g).subs(y,1-x)-a*x*(A-1)+b*x*(1-x)*(l-1))
J=s.Matrix([f,g]).jacobian([x,y])
X=(1-A)/(l-1)
Y=(l*A-1)/(l-1)
for tag,i,j,det in [('zero',0,0,a*A*b),('S',A,0,-a*A*b*(1-l*A)),('R',0,1,-b*a*(A-1)),('mix',X,Y,a*b*X*Y*(1-l))]:
    sub={x:i,y:j}
    check(tag+' S',f.subs(sub))
    check(tag+' R',g.subs(sub))
    check(tag+' determinant',J.det().subs(sub)-det)
D=v*C/(u+v)
check('concentration steady', (C-D)/u-D/v)
rho,r,alpha,beta,c=map(R,('0.0318','0.02','0.0808','1.5','0.0236'))
lo=c*34/24
hi=(c+rho*beta/(alpha*(beta+r)))*34/24
check('onset rounded',asint(R('.03335')<lo<R('.03345')),1)
check('threshold rounded',asint(R('.5835')<hi<R('.5845')),1)
A0=1-alpha*(R('0.585')*24/34-c)/rho
check('high exposure sensitive-only equilibrium',asint(0<A0<r/(r+beta)),1)
check('high exposure exact state',f.subs({x:A0,y:0,A:A0}))
check('resistant axis cannot be created',g.subs(y,0))

payload = dict(problem_id='metronomic-chemotherapy-modulates-clon-ancers13092239', tool='SymPy', verified=True,
               source_sha256='34e61173f04ae0a12ede39750a5fe49962eab7ea2faa3cf61f87b65dc44dea43', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
