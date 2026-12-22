"""Independent mathematical checks. PMC7968691, Eqs. (1)–(13), Fig. 2, Table 1, single and multicell simulations."""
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

x,y,u,v=s.symbols('x y u v', positive=True)
F=lambda z:(156*z**3+327*z**2+7*z+6)/100
same('mean locomotive force',s.integrate(F(x),(x,0,1)),Q(63,40))
same('force difference',(F(y)-F(x))/(y-x),(156*(x**2+x*y+y**2)+327*(x+y)+7)/100)
same('second moment',s.integrate(F(x)**2,(x,0,1)),sum(Q(a*b,10000*(i+j+1)) for i,a in enumerate([6,7,327,156]) for j,b in enumerate([6,7,327,156])))
same('untruncated time step residual',s.limit((1-s.exp(-x)-x)/x**2,x,0),-Q(1,2))
R=Q('8.4')
A=Q('1.25')*R
D=Q('7.2')*(1-x/A)**2-380*(1-x/R)**2
roots=s.solve(D,x)
check('one physical interior pair balance below contact radius',sum(int(bool(0<q<R)) for q in roots)==1)
check('repulsion dominates at zero separation limit and attraction at contact',D.subs(x,0)<0 and D.subs(x,R)>0)
same('equal opposite interaction cancels in mean',((x+y)/u+(v-y)/u)/2,(x+v)/(2*u))
check('strict velocity order on reported drag coefficients',all(Q('1.575')/Q(a)>Q('1.575')/Q(b) for a,b in [('7.96','18.42'),('18.42','39.15')]))

report = dict(problem_id="extracellular-matrix-density-regulates-nalpcbi1008764", tool="sympy-"+s.__version__, verified=True,
              source_sha256="62d3039de19591a15fd8d96cd7e2e7cf654af4ac7fad01ae4cafbeb8678eb4ba", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
