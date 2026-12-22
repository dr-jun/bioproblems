# PMC2766098 · Parallel flow chamber Eq. (1), Eqs. (2)–(8), Figs. 5–6
import json, hashlib
from pathlib import Path
import sympy as s

Q = s.Rational
checks = {}


def test(name, claim, value=True):
    if not claim or name in checks:
        raise ValueError(name)
    checks[name] = str(value)


def zero(name, expr):
    test(name, s.simplify(expr) == 0, 0)


y,h,w,mu,q,a,t,r,b,c,f,j=s.symbols('y h w mu q a tau rho delta c f j', positive=True)
v=6*q*y*(h-y)/(w*h**3)
zero('no slip at bottom',v.subs(y,0))
zero('no slip at top',v.subs(y,h))
zero('cross section rate',w*s.integrate(v,(y,0,h))-q)
tau=mu*s.diff(v,y).subs(y,0)
zero('corrected shear',tau-6*mu*q/(w*h**2))
zero('printed excess divisor',6*mu*q/(w*h**3)-tau/h)
load=10*s.pi*a*a*t+2*12*s.pi*a**3*t/(a*j)
hold=2*s.pi*a*b*r*f/c
tc=b*r*f*j/(a*c*(5*j+12))
zero('detachment balance',(hold-load)*c*j-2*s.pi*a*a*c*(5*j+12)*(tc-t))
zero('size penalty at fixed contact angle',s.diff(tc,a)+tc/a)
zero('angle benefit',s.diff(tc,j)-12*b*r*f/(a*c*(5*j+12)**2))


payload = dict(problem_id='flow-dynamics-binding-detachment-233bir20090544', source_xml_sha256='c310792bf47957d27ae927654b949d21393c248f64135fbfb4b55760306e2525',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
