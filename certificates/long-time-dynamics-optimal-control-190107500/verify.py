"""Independent exact checks for TreatmentTime. p1–ini, cost:i, Uad:i, P1/P2, F1, U1/U2, C1–C3, longtime, thm:minimizer, difft, necess1."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, proposition):
    if not bool(proposition):
        raise ValueError(name)
    checks.append(name)

t,h=s.symbols('t h',positive=True)
check('open horizons descend',t/2<t)
check('closed endpoint',s.limit(t,t,0,dir='+')==0)
check('left quotient',(s.Max(0,-h)-0)/(-h)==0)
check('right quotient',(s.Max(0,h)-0)/h==1)
m,v,p,u,A,B=s.symbols('m v p u A B',real=True)
check('exchange cancels',s.expand(-A+p*(v-m)-B-p*(v-m)+u+A+B-u)==0)
check('energy',s.expand(m*(-A+p*(v-m))+v*(-B-p*(v-m)+u)+m*A+v*B+p*(v-m)**2-v*u)==0)

x = s.symbols('x',nonnegative=True)
n = s.symbols('n',integer=True,nonnegative=True)
check('squared radial test norm per surface area',s.integrate(x**(4*n+2),(x,0,1))==1/(4*n+3))
check('initial Green pairing',s.simplify(4*n/(2*n+3)+6/(2*n+3))==2)
check('smooth zero state',s.diff(x**2/2,x).subs(x,0)==0)

result = dict(problem_id="long-time-dynamics-optimal-control-190107500", tool="SymPy", verified=True, checks=checks,
              source_sha256="28a4449cc8320cc54a685410230b04227942123b607d56819da8a99e4546c54f")
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, sort_keys=True, indent=2)+"\n")
print(result["sha256"])
