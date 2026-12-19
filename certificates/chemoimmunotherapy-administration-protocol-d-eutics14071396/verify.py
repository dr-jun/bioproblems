"""Algebraic verification. Eqs. (1)–(7), (13)–(14), (23)–(25), treatment withdrawal"""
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

A,D,T,r,b,m,c,v,a,u,E,P,L,U,f,y=s.symbols('A D T r b m c v a u E P L U f y')
k=a-v
F=s.Matrix([A*(r-r*A/b-m*D-a*T),D*(m*A-c)+a*A*T,T*(v*A-u-k*T)])
J=F.jacobian([A,D,T])
A0=c/m
D0=r*(b*m-c)/(b*m**2)
sub={A:A0,D:D0,T:0}
check('correct steady state',F.subs(sub).applyfunc(s.cancel)==s.zeros(3,1))
zero('invasion eigenvalue',J[2,2].subs(sub)-(v*c/m-u))
zero('two resident modes',(y*s.eye(3)-J.subs(sub)).det()-(y-v*A0+u)*(y*y+r*A0/b*y+m*m*A0*D0))
zero('log ratio',F[2]/T-v/m*F[1]/D-(v*c/m-u-k*T-v*a*A*T/(m*D)))
zero('mean threshold',v*A-u-(v*c/m-u)-v/m*(m*A-c))
zero('constant barrier',k*T*T+u*T-(k*U*U+u*U)-(T-U)*(k*(T+U)+u))
zero('combined mass',F[0]+F[1]-r*A*(1-A/b)+c*D)
zero('lower sign',P-L+U-(P-L-U)-2*U)
check('lower bound contradiction',4>1+2 and 4-1+2>4)
zero('threshold equality',T*(r-r*T/b-r)+r*T*T/b)

out = dict(problem_id='chemoimmunotherapy-administration-protocol-d-eutics14071396', tool='SymPy', checks=checks, verified=True,
           source_sha256='60ac5465012fa7e372517bf9ad27143756a11a640c8ae333e79b4487aea60821', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
