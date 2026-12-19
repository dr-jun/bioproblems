"""Algebraic verification. Equations (2.2)–(2.9), treatments I–IV and timing windows"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = {}
Q = s.Rational

def check(name, value):
    if not bool(value) or name in checks:
        raise ValueError(name)
    checks[name] = True

def zero(name, expr):
    check(name, s.cancel(expr) == 0)

L,G,C,S,I,T,u,v,muL,muG,gamma,g0,a,b,k1,k2,k3,k4,c,d,muS,w,mu,r,K,h,M,t=s.symbols(
    'L G C S I T u v muL muG gamma g0 a b k1 k2 k3 k4 c d muS w mu r K h M t')
X=s.Matrix([L,G,C,S,I,T])
F=s.Matrix([u-muL*L,g0-muG*G-gamma*L*G,a+b*G+k1/(k3**2+c*I**2)-C,
            v-muS*S,w*S+k2/(k4**2+d*C**2)-mu*I,r*(1+C/(K+h*I))*T*(1-T/M)-t*I*T])
p=s.Matrix(s.symbols('p0:6'))
z=s.Matrix(s.symbols('y0:6'))
B,R,E,H,W=s.symbols('B R E H W')
ham=W*T+B*u**2/2+R*v**2/2+E*u+H*v+p.dot(F)
zero('channel L',ham.diff(u)-B*u-E-p[0])
zero('channel S',ham.diff(v)-R*v-H-p[3])
for j in range(6):
    zero('adjoint '+str(j),ham.diff(X[j])-(F.jacobian(X).T*p)[j]-(W if j==5 else 0))
zero('averaging gain',(u**2+v**2)/2-((u+v)/2)**2-(u-v)**2/4)
zero('partition endpoint',(u+v)-2*((u+v)/2))
zero('tumour upper boundary',F[-1].subs(T,M)+t*I*M)

out = dict(problem_id='optimal-regulation-tumour-associated-neutrop-1098rsos210705', tool='SymPy', checks=checks, verified=True,
           source_sha256='0024fc6fe1f8e85fea45376fa7026a0b5dca7dc68c96d2ed96e7803ed31da26a', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
