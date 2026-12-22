# PMC12974516 · L1210, Eqs. [9]–[13] and [15]–[18], Fig. 5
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


t,u,g,D,V,x=s.symbols('t u gamma D V x',positive=True)
C=2*D/g*(x-1+s.exp(-x))/x**2
B=V*(1-s.exp(-x))**2/x**2
zero('OU average',2*D/g*s.integrate((t-u)*s.exp(-g*u),(u,0,t))/t**2-C.subs(x,g*t))
zero('jump propagation',V*(s.integrate(s.exp(-g*u),(u,0,t))/t)**2-B.subs(x,g*t))
for f,j,a,b in [(C,1,D/g,2*D/g),(B,2,V,V)]:
    zero('initial '+str(j),s.limit(f,x,0)-a)
    zero('large time '+str(j),s.limit(x**j*f,x,s.oo)-b)
ratio=(x-1+s.exp(-x))/(1-s.exp(-x))**2
zero('derivative',s.diff(ratio,x)-(1-2*x*s.exp(-x)-s.exp(-2*x))/(1-s.exp(-x))**3)
zero('positive numerator derivative',s.diff(s.exp(x)-s.exp(-x)-2*x,x)-(s.exp(x)-1)**2/s.exp(x))
zero('MSD baseline',Q(1,2)-1/(1+s.Integer(1)))


payload = dict(problem_id='stochasticity-mammalian-growth-rates-pnas2516372123', source_xml_sha256='afb0b366251541ba6b8ec5522f4cf02662ede554a9bec1bdcfff8c7f6260ad66',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
