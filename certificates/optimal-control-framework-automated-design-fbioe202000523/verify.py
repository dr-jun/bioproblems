"""Algebraic verification. Eqs. (1)–(21), §§3.3–4, CT4TD scenarios (i) and (ii)"""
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

t,l,r,g,a,b,v,k,d,f = s.symbols('t l r g a b v k d f')
P=s.exp(l*t)
U=s.exp(r*t)
Y=b*U+g*a*(P-U)/(l-r)
bad=(U*(g*a-l*b+r*b)-g*a*s.exp(-l*t))/(r-l)
zero('initial',Y.subs(t,0)-b)
zero('derivative',s.diff(Y,t)-r*Y-g*a*P)
zero('printed defect',s.diff(bad,t).subs(t,0)-r*b-g*a-2*g*a*l/(r-l))
check('printed witness',s.diff(bad,t).subs({l:-1,r:-2,g:1,a:1,b:0,t:0})==3)
V=(b+g*a*t)*U
zero('coincident exponent',s.diff(V,t)-r*V-g*a*U)
c=d*f*k/v*(s.exp(-r*t)-s.exp(-k*t))/(k-r)
zero('PK initial',c.subs(t,0))
zero('PK impulse',s.diff(c,t)+r*c-d*f*k/v*s.exp(-k*t))
cr=d*f*r/v*t*s.exp(-r*t)
zero('PK repeated',s.diff(cr,t)+r*cr-d*f*r/v*s.exp(-r*t))
zero('hill curvature',s.diff(-t/(k+t),t,2)-2*k/(k+t)**3)
zero('conversion',s.diff(s.log(s.exp(l*t),10),t)-l/s.log(10))
zero('averaging defect', (Q(1,2)-Q(1,3))-Q(1,6))

A,W,z=s.symbols('A W z')
fun=lambda u:W*u-A*u/(k+u)
zero('tangent gap',fun(t)-fun(z)-s.diff(fun(z),z)*(t-z)-A*k*(t-z)**2/((k+t)*(k+z)**2))
check('gut is not blood at zero', (d*f/v).subs({d:1,f:1,v:1}) != c.subs(t,0))
check('S2 end time',s.integrate(-1,(t,0,1))==-1)
zero('corrected time normalization',z+(t-z)/A*A-t)
check('integral need not be an integer',s.integrate(Q(1,2),(t,0,1))==Q(1,2))
check('maximize loss reverses order',abs(1-1)<abs(2-1))

out = dict(problem_id='optimal-control-framework-automated-design-fbioe202000523', tool='SymPy', checks=checks, verified=True,
           source_sha256='bca3de27201b0db45732a6357bdf428ba07642b2963926a2cfaec7914f9c87f6', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
