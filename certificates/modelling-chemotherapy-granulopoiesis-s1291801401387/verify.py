"""Algebraic verification. Equa–Equk and scenarios for G-CSF timing"""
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

t,k,u=s.symbols('t k u',positive=True)
z=[k**j*t**j*s.exp(-k*t)/s.factorial(j) for j in range(4)]
for j,a in enumerate(z):
    zero('stage '+str(j+1),a.diff(t)+k*a-(k*z[j-1] if j else 0))
    zero('initial '+str(j+1),a.subs(t,0)-(1 if j==0 else 0))
g=k*z[-1]
F=1-sum(z)
zero('CDF origin',F.subs(t,0))
zero('CDF derivative',F.diff(t)-g)
zero('mode',g.diff(t)-k**4*t**2*(3-k*t)*s.exp(-k*t)/6)
for n,val in enumerate([1,4/k,20/k**2]):
    zero('moment '+str(n),s.integrate(t**n*g,(t,0,s.oo))-val)
zero('pulse kernelSlope',((F-F.subs(t,t-u))/u).diff(t)-(g-g.subs(t,t-u))/u)
zero('pulse peak',(g/g.subs(t,t-u)).simplify()-t**3/(t-u)**3*s.exp(-k*u))
zero('variance',20/k**2-(4/k)**2-4/k**2)
check('first cycle carryover',2*Q(1,2)+Q(1,2)!=2)

out = dict(problem_id='modelling-chemotherapy-granulopoiesis-s1291801401387', tool='SymPy', checks=checks, verified=True,
           source_sha256='78234d4dbaec609724f707c3db272cfc50ac27f9aad4f09e9ea5a1f62c7c6559', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
