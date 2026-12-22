# PMC3851989 · Methods, Eqs. (1)–(3), β=1 and β=2, cutoff 0.1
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


x,y,w,c,d,L=s.symbols('x y w c d L',positive=True)
D=4*w*x*y+L*(c*x+d*y)
P=x*(2*w*y+L*c)/D
Qy=y*(2*w*x+L*d)/D
zero('simplex',P+Qy-1)
zero('zero support',P.subs(x,0))
zero('quadratic growth',s.diff(2*w*x*(1-x)+L*(c*x+d*(1-x)),x)-(2*w*(1-2*x)+L*(c-d)))
zero('binary ascent symmetric',P.subs({y:1-x,d:c})-Q(1,2)-L*c*(x-Q(1,2))/(4*w*x*(1-x)+L*c))
zero('beta2 norm failure',(x*P+y*Qy).subs({x:Q(3,5),y:Q(4,5),w:0,d:c})-Q(5,7))
test('vertex not local maximum',2*Q(1,100)*Q(99,100)>0)
zero('interior saddle support',2*(Q(1,2)+x)**2+2*(Q(1,2)-x)**2-(1+4*x**2))


payload = dict(problem_id='identification-mutated-core-cancer-modules-6175205097s2s4', source_xml_sha256='944967db18c2d69a0cd9bc842aa57e5620ddf78f0ef84b0fe37b3627164061bd',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
