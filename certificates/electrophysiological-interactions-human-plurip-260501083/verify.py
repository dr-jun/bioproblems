"""Independent mathematical checks. 2605.01083, Inner boundary: mathematical formulation, Tests for inner boundary approximations, 1j-exact and 2j-exact."""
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

x,t=s.symbols('x t',real=True)
u=s.sqrt(2)*s.cos(2*x+s.pi/4)*s.exp(-3*t)
v=-s.sqrt(2)*s.cos(x-s.pi/4)*s.exp(-3*t)
for i,(D,F,h) in enumerate([(Q(3,4),u,-s.pi/8),(3,v,s.pi/4)]):
    same('bulk '+str(i),D*s.diff(F,x,2),s.diff(F,t))
    same('outer '+str(i),s.diff(F,x).subs(x,h),0)
for i,b in enumerate([1,Q(1,2)]):
    jump=(u-b*v).subs(x,0)
    same('left defect '+str(i),Q(3,4)*s.diff(u,x).subs(x,0)+jump,[Q(1,2),0][i]*s.exp(-3*t))
    same('right defect '+str(i),-3*b*s.diff(v,x).subs(x,0)-jump,[1,0][i]*s.exp(-3*t))
j,r=s.symbols('j r',positive=True)
F=s.besselj(0,j*r/2)
same('radial eigenfunction',s.simplify(s.diff(F,r,2)+s.diff(F,r)/r),-j**2/4*F)
same('printed decay',j/2*(j/2)**2,j**3/8)
same('corrected decay',4/j**2*(j/2)**2,1)
same('corrected flux',4/j**2*s.diff(F,r).subs(r,1),-2*s.besselj(1,j/2)/j)
check('root bracket',s.besselj(1,Q(383,100)).evalf(30)>0 and s.besselj(1,Q(384,100)).evalf(30)<0)

report = dict(problem_id="electrophysiological-interactions-human-plurip-260501083", tool="sympy-"+s.__version__, verified=True,
              source_sha256="222028dc03bd95a6c25f7df0b332b0111e3782ed427a85a9d4d6882c685b59a6", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
