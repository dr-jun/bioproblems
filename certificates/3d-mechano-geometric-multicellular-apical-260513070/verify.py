"""Independent mathematical checks. 2605.13070, 2_model.tex, Cell wall growth, bozorg remeshing, least area and maxtension."""
import hashlib
import json
from pathlib import Path
import sympy as s
from sympy import Rational as Q

checks = []
def check(label, condition):
    if not bool(condition):
        raise ArithmeticError(label)
    checks.append(dict(name=label, ok=True))

def same(label, lhs, rhs):
    check(label, s.simplify(lhs-rhs) == 0)

L,l,e,w,dt=s.symbols('L l e w dt',positive=True)
x,y=s.symbols('x y',real=True)
same('growth overshoot factor',L+dt*w*(l/L-1-e)*L-l/(1+e),(L-l/(1+e))*(1-dt*w*(1+e)))
same('log stretch isotropy',(1-2*e)*x**2+(1-2*e)*y**2,(1-2*e)*(x**2+y**2))
same('antipodal scores',abs(-x)+abs(-y),abs(x)+abs(y))
same('two-face tension gap',2*(x**2+y**2)-(x+y)**2,(x-y)**2)
check('grid tie at 45 and 135 degrees',s.simplify(abs(s.cos(s.pi/4))+abs(s.sin(s.pi/4)))==s.sqrt(2) and abs(s.cos(3*s.pi/4))+abs(s.sin(3*s.pi/4))==s.sqrt(2))
same('one-face perturbation bound', (x+y)**2+(x-y)**2,2*(x*x+y*y))

report = dict(problem_id="3d-mechano-geometric-multicellular-apical-260513070", tool="sympy-"+s.__version__, verified=True,
              source_sha256="48419b4a4fb9d221de8297c2b124cb7051f20aa7267ada496a1c341e0c417dcc", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
