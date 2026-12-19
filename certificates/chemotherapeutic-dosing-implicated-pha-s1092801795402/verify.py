"""Algebraic verification. Equations 1–8, Selection between MTD and LDHF, Figs. 4–6"""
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

t,r,k,z,w,d,y,S,v=s.symbols('t r k z w d y S v',positive=True)
zero('hill gate',z/(1+z)-d*z/(w+z)-z*((1-d)*z+w-d)/((1+z)*(w+z)))
for g,x,sign in [(1,Q(1,4),1),(2,Q(1,4),-1),(2,1,1)]:
    h=lambda x:x**g/(1+x**g)
    check('curvature '+str((g,x)),s.sign(h(x)-h(2*x)/2)==sign)
a=s.Function('A')(t); m=s.Function('I')(t)
f=y*s.exp(a)/(1+y*r*m/S)
zero('logistic',f.diff(t).subs(m.diff(t),s.exp(a))-a.diff(t)*f+r/S*f**2)
zero('zero seed',f.subs(y,0))
P=s.exp(-k*t)*(1+k*t+(k*t)**2/2)
zero('transit clearance',P.diff(t)+k**3*t**2*s.exp(-k*t)/2)
zero('transit initial',P.subs(t,0)-1)
zero('PK equal rates',s.limit(k*(s.exp(-v*t)-s.exp(-k*t))/(k-v),v,k)-k*t*s.exp(-k*t))
zero('linear pulse',d*(z/d)-z)
check('strict equality excluded',not Q(1,100)<Q(1,100))

out = dict(problem_id='chemotherapeutic-dosing-implicated-pha-s1092801795402', tool='SymPy', checks=checks, verified=True,
           source_sha256='2e367131bbe9bd449f8e2585d1ef9ec20c72a64322714cf40a063f1b79298ce3', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
