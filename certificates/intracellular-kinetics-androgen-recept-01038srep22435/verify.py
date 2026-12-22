"""Independent mathematical checks. PMC4776155, mICS Eqs. (2)–(9)."""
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

d,t,w,z,h,u,v,a,b=s.symbols('d t w z h u v a b',positive=True)
g=(1+4*d*t/w)**-1*(1+4*d*t/z)**(-Q(1,2))*s.exp(-h/(w+d*t))
L=s.diff(g,d)/g
same('diffusion log derivative',L,t*(h/(w+d*t)**2-4/(w+4*d*t)-2/(z+4*d*t)))
for H,r in [(1,-Q(19,20)),(8,Q(4,5))]:
    same('opposite slope '+str(H),L.subs({w:1,z:1,t:1,d:1,h:H}),r)
same('zero lag',g.subs(t,0),s.exp(-h/w))
same('two profile determinant',s.Matrix([[1,1],[u,v]]).det(),v-u)
same('isotropic recovery',((a+b)*v-(u*a+v*b))/(v-u),a)
same('anisotropic recovery',((a+b)*u-(u*a+v*b))/(u-v),b)
same('singular ambiguity',(a+1)*u+(b-1)*u,(a+b)*u)
theta=s.symbols('theta',real=True)
same('equal widths rotation',s.trigsimp((a*s.cos(theta)-b*s.sin(theta))**2+(a*s.sin(theta)+b*s.cos(theta))**2),a*a+b*b)

report = dict(problem_id="intracellular-kinetics-androgen-recept-01038srep22435", tool="sympy-"+s.__version__, verified=True,
              source_sha256="7c4f3cff2691f1cdc7d4415c6683db138220f7a242e7377fd27817f9014752bc", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
