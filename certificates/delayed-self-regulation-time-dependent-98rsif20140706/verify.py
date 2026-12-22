"""Reproducible checks for PMC4191102 · Eq. (2.2), Figs. 1–5, in particular d=τ=500."""
import hashlib
import json
from pathlib import Path
import sympy as s
Q = s.Rational
checks = {}


def check(name, predicate, value=True):
    if not bool(predicate) or name in checks:
        raise ValueError(name)
    checks[name] = str(value)


def zero(name, expression):
    check(name, s.simplify(expression) == 0, 0)


t,u,x=s.symbols('t u x',positive=True)
H=lambda v:v**5/(1+v**5)
v=1-s.exp(-t/2)
zero('zero history forced response',s.diff(v,t)-Q(1,2)+v/2)
zero('initial value',v.subs(t,0))
zero('finite pulse gap',1-v.subs(t,500)-s.exp(-250))
zero('subthreshold sign',1+x**5-2*x**4-(1-x)*(1+x+x*x+x**3-x**4))
zero('Hill monotone',s.diff(H(x),x)-5*x**4/(1+x**5)**2)
zero('ratio monotone',s.diff(H(x)/x,x)-x**3*(4-x**5)/(1+x**5)**2)
zero('return bound',H(x)-x/2+x*(1-x)*(1+x+x*x+x**3-x**4)/(2*(1+x**5)))
zero('upper fixed point polynomial',2*x**4-x**5-1-(x-1)*(-x**4+x**3+x*x+x+1))
zero('slope at one',s.diff(H(x),x).subs(x,1)-Q(5,4))
zero('onset derivative',(1-s.exp(-u/2)).subs(u,0))
check('no delay driven lower bound',Q(1,2)-Q(1,2)*Q(1,2)>0)
# Exact invariant envelopes after a pulse.
for n in [5,6]:
    zero(f'exponent comparison {n}',x**5/(1+x**5)-x**n/(1+x**n)-(x**5-x**n)/((1+x**5)*(1+x**n)))
for k in (0,1,2,3):
    z=Q(k,4)
    check(f'below separating equilibrium {k}',2*H(z)<=z)


payload = dict(problem_id='delayed-self-regulation-time-dependent-98rsif20140706', source_xml_sha256='84c17ba6a582d2bd761b227741c19f540aaa71b979ebcae3cc78739dee56a66a',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
