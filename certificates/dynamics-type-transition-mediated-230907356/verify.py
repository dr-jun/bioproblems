"""Algebraic verification. G0 cell cycle, epiphi, numerical scheme, kinetic and parameter tables"""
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

p,q,m,v,b,w=s.symbols('p q m v b w',positive=True)
phi=Q(2,25)+4*b*v**2/(1+4*v**2)
zero('gradient',s.diff(phi,v)-8*b*v/(1+4*v**2)**2)
zero('conditional mean',m*phi/(m*phi+m*(1-phi))-phi)
zero('variance',m**2*phi*(1-phi)/(m**2*(m+1))-phi*(1-phi)/(m+1))
check('inheritance endpoints',phi.subs(v,0)==Q(2,25) and phi.subs({v:1,b:1})==Q(22,25))
check('illegal positive coefficient',phi.subs({v:1,b:2})>1)
zero('entry probability',p/(p+q)-(p/4+(1-(p+q)/4)*p/(p+q)))
Z=2*w*p/(p+q)
zero('renewal gap',(Z-1)*(p+q)-((2*w-1)*p-q))
step=(1-Q(1,20000))**16
check('tabulated step threshold',598<1600*step-1000<599)
check('TA survival steps',(1-Q(1,20000))**8>step)
check('division cap',2**16==2*2**15)
check('resting removal plus entry',(Q(4,100)+2*Q(1,100))/4<1)

out = dict(problem_id='dynamics-type-transition-mediated-230907356', tool='SymPy', checks=checks, verified=True,
           source_sha256='e87ff19c35dde554c75b4148ed2d743bfe8ac62d4c8368d1e6b8c4462c88fa24', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
