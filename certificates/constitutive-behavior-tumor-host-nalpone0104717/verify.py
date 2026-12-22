"""Reproducible checks for PMC4128744 · Eqs. (1)–(9), Figs. 3–7, Tables 1–2."""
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


K,G,g,b,x,c,L,M,t,A,C,Q0=s.symbols('K G g b x c L M t A C Q0',positive=True)
H=3*K*g/(3*K+4*G)
P=4*G*H
zero('traction',3*K*(H-g)+P)
zero('pressure',s.diff(P,G)-36*K**2*g/(3*K+4*G)**2)
zero('size',s.diff(H,G)+12*K*g/(3*K+4*G)**2)
zero('host limit',s.limit(P,G,s.oo)-3*K*g)
zero('no host',s.limit(H,G,0)-g)
zero('growth reversal',1-b*P-(3*K+4*G*(1-3*b*K*g))/(3*K+4*G))
rate=A*(1-b*P)
l=M*s.exp(s.log(L/M)*s.exp(-rate*t))
zero('initial',l.subs(t,0)-L)
zero('stretch',s.diff(l,t)/l+rate*s.log(l/M))
zero('neo bulk',s.diff(K*(x**3-1)**2/2,x)/(3*x**2)-K*(x**3-1))
zero('exponential bulk',s.diff(C*(x**3-1)**2,x)/(3*x**2)-2*C*(x**3-1))
zero('Blatz-Ko bulk',s.diff(G*(3*x**2-3-2*(x**(-3*Q0)-1)/(-Q0))/2,x)/(3*x**2)-G*(1/x-x**(-3*Q0-3)))
for i,j in [(10,15),(15,30)]:
    check('host order '+str(j),P.subs({K:10,g:1,G:i})<P.subs({K:10,g:1,G:j}))


payload = dict(problem_id='constitutive-behavior-tumor-host-nalpone0104717', source_xml_sha256='2971c9b6d41cd454ffc852609ca3d034ad1835803439db523b32b373236fbc32',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
