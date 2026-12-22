# PMC11469229 · Eqs. (1)–(8), Fig. 4a and vascular mechanics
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


x,r,L=s.symbols('x r L',positive=True)
h=x/s.sin(x)-1
D=L*s.tan(x/2)/2
zero('radius cancellation',r*x/(r*s.sin(x))-1-h)
zero('critical term',s.diff(s.sin(x)-x*s.cos(x),x)-x*s.sin(x))
zero('sagitta',(D.subs(L,2*r*s.sin(x))-r*(1-s.cos(x))).rewrite(s.exp))
zero('straight',s.limit(h,x,0))
zero('strain leading',s.limit(h/x**2,x,0)-Q(1,6))
zero('deflection leading',s.limit(D/(L*x),x,0)-Q(1,4))
zero('strain to deflection',s.limit((D/L)**2/h,x,0)-Q(3,8))
zero('quarter turn',D.subs(x,s.pi/2)-L/2)


payload = dict(problem_id='computational-biomechanics-framework-m-2adhm202201830', source_xml_sha256='8b6e8fbffd3d747b6e09a6b470f633e4770081e832b1021bdba837c853440517',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
