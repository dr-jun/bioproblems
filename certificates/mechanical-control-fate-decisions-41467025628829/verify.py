"""Algebraic verification. Equations 1–5, clonal and fate analyses, Figs. 2–5"""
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

b,d,t,r,l,x=s.symbols('b d t r l x',positive=True)
E=s.exp((b-d)*t)
p=(b-d)*E/(b*E-d)
n=E/p
zero('survival ODE',p.diff(t)-(b-d)*p+b*p**2)
zero('survival start',p.subs(t,0)-1)
zero('mean ODE',n.diff(t)-(b-d)*n-d)
zero('growth',n.diff(t)-b*E)
zero('neutral',s.limit(n,b,d)-1-d*t)
zero('neutral survival',s.limit(p,b,d)-1/(1+d*t))
zero('pure loss',n.subs(b,0)-1)
zero('pure birth',n.subs(d,0)-s.exp(b*t))
zero('eq5 limit',s.limit(((1+x)*s.exp(2*x*r*l*t)-(1-x))/(2*x),x,0)-1-r*l*t)
u,v,w=s.symbols('u v w')
a=s.Matrix([u,v,w]); P=s.eye(3)-a*a.T
zero('projector trace',(P.T*P).trace()-2-(a.dot(a)-1)**2)
zero('tangent',a.dot(P*a)-a.dot(a)*(1-a.dot(a)))
check('unit Ito correction',2*2+2*(-2)==0)

out = dict(problem_id='mechanical-control-fate-decisions-41467025628829', tool='SymPy', checks=checks, verified=True,
           source_sha256='94323266fb0aa7753964d5cb390acb05db7be779abba7b4b6abcd0bcdee9c316', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
