"""Independent mathematical checks. PMC6221541, Eqs. (1)–(6), Figs. 1K–M, 4S–U and 5G–I, supplementary RD script."""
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

u,v,q=s.symbols('u v q')
for i,(d,D,c) in enumerate([(Q(8,100),Q(6,10),Q(4,100)),(Q(35,1000),Q(895,1000),Q(4,100)),(Q(35,1000),Q(895,1000),Q(1,100))]):
    A=s.Matrix([[Q(5,100),-Q(8,100)],[Q(16,100),-d]])
    x=A.inv()*s.Matrix([-c,Q(5,100)])
    check('interior '+str(i),0<Q(3,100)*x[0]<Q(1,5) and 0<d*x[1]<[Q(1,2),Q(3,10),Q(3,10)][i])
    check('zero mode '+str(i),A.det()>0 and (bool(A.trace()<0)==(i==0)))
    dx=Q(75,128);dt=dx**2/(8*D)
    for j,(loss,rate) in enumerate([(Q(3,100),Q(2,100)),(d,D)]):
        check('positive stencil '+str((i,j)),1-dt*loss-4*dt*rate/dx**2>0)
    if i==0:
        p=(A-s.diag(Q(2,100),D)*q).det()
        same('dispersion',p,(30*q*q-71*q+22)/2500)
        for m in [1,Q(11,10)]:check('negative endpoints '+str(m),p.subs(q,m)<0)
    else:check('smaller time step '+str(i),dt<dx**2/(8*Q(6,10)))
check('exact mode enclosure',1<(Q(314,100)*24/75)**2<(Q(22,7)*24/75)**2<Q(11,10))

report = dict(problem_id="ancient-turing-like-patterning-6sciadvaau5484", tool="sympy-"+s.__version__, verified=True,
              source_sha256="0b6e6d8ada8ac203b36c49d213be1eb5a5ca7c69f332a4eab2d28944e76862be", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
