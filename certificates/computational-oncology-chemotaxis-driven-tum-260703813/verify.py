"""Algebraic verification. nondim-model, nondim-noflux, thm:tumour-free-threshold, prop:coexistence-equilibria"""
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

q,u,s0,s1,d,b,a,g,l,X,D1,D2,D3,r=s.symbols('q u s0 s1 d b a g l X D1 D2 D3 r')
M=s.Matrix([[1-s0/d-D1*q,0,0],[-b*s0/d,-d-D2*q,s1+X*s0*q/d],[a+g*s0/d,0,-l-D3*q]])
zero('all modes',(r*s.eye(3)-M).det()-(r-1+s0/d+D1*q)*(r+d+D2*q)*(r+l+D3*q))
N=u*(a+g*(1-u));w=N/l
F=s0+s1*w/(1+w)-(d+b*u)*(1-u)
P=(s0-(d+b*u)*(1-u))*(l+N)+s1*N
zero('polynomial',(l+N)*F-P)
zero('left',P.subs(u,0)-(s0-d)*l)
zero('right',P.subs(u,1)-s0*(l+a)-s1*a)
check('degree',s.degree(P,u)==4)
zero('signal',a*u+g*u*(1-u)-l*w)
zero('zero signal',P.subs({a:0,g:0})-l*(s0-(d+b*u)*(1-u)))
check('multiple coexisting',s.Poly(P.subs({a:1,g:0,s0:Q(11,10),s1:0,b:3,l:1,d:1}),u).count_roots(0,1)==2)
t,c=s.symbols('t c',positive=True)
U=c/(1+c*t)
zero('nonlinear neutral',U.diff(t)+U**2)

out = dict(problem_id='computational-oncology-chemotaxis-driven-tum-260703813', tool='SymPy', checks=checks, verified=True,
           source_sha256='8ad405c05766e49a4259332593e5c0bf692e991854115aa2f35c388e49bc887a', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
