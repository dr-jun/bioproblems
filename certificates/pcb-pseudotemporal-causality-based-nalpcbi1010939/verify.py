"""Independent mathematical checks. PMC10057809, Theorem 1, Eqs. (3)–(8), S5 Text (9)–(18)."""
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

r,e,z,m,L=s.symbols('r e z m L',positive=True)
t=r+e*r*(1-r)
same('root',t.subs(r,0),0)
same('endpoint',t.subs(r,1),1)
same('derivative margin',s.diff(t,r)-(1-e),2*e*(1-r))
same('L2 squared',s.integrate((t-r)**2,(r,0,1)),e**2/30)
B=s.Matrix([[1,1,1]])
C=s.ones(3)-s.eye(3)
Bt=B+s.Matrix([[Q(1,2),-Q(1,2),0]])
Ct=C+s.Matrix([[0,Q(1,2),-Q(1,2)],[0,0,0],[0,0,0]])
for j,(b,c) in enumerate([(B,C),(Bt,Ct)]):
    same('constant X '+str(j),Q(1,2)*((b*s.ones(3,1))[0]-3),0)
    check('constant U '+str(j),c*s.ones(3,1)==2*s.ones(3,1))
    check('off diagonal '+str(j),c.diagonal()==s.zeros(1,3))
same('X gap',(B-Bt).norm()**2,Q(1,2))
same('U1 gap',(C-Ct)[0,:].norm()**2,Q(1,2))
T=s.Matrix([[0,0],[1,1]])
check('kernel alias',T*s.Matrix([1,-1])==s.zeros(2,1))
check('ridge chooses zero',(T.T*T+z*s.eye(2)).inv()*T.T*s.zeros(2,1)==s.zeros(2,1))
same('integrated norm spike',s.integrate((1-r/e)**2,(r,0,e)),e/3)
same('corrected bound',m*((L*e)/m)**2,L**2*e**2/m)

report = dict(problem_id="pcb-pseudotemporal-causality-based-nalpcbi1010939", tool="sympy-"+s.__version__, verified=True,
              source_sha256="d9c04c0b11d3db952ae523d7ed0cb3c4e5495d64b6594eae1a215f3b844cfb25", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
