"""Independent mathematical checks. PMC6424469, Eqs. (1)–(6), generic motifs and early T cell commitment."""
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

a,b,c,d,x,y,z,u,v,w=s.symbols('a b c d x y z u v w',real=True)
A=s.Matrix([[a,b],[c,d]]); S=s.Matrix([[x,y],[y,z]])
D=s.Matrix([[u,v],[v,w]])
bad=S*A.T+A.T*S+2*D
ok=S*A.T+A*S+2*D
same('antisymmetric defect of Eq 4',bad[0,1]-bad[1,0],(c-b)*(x+z))
check('repair is symmetric',ok==ok.T)
test={a:-1,b:1,c:0,d:-1,x:1,z:1,y:0,u:1,v:0,w:1}
check('stable drift counterexample',bad.subs(test)==s.Matrix([[0,0],[2,0]]))
check('correct tangent',ok.subs(test)==s.Matrix([[0,1],[1,0]]))
station=s.Matrix([[Q(3,2),Q(1,2)],[Q(1,2),1]])
check('Lyapunov solution',A.subs(test)*station+station*A.subs(test).T+2*s.eye(2)==s.zeros(2))
check('positive definite',station.det()==Q(5,4))
same('hill duality',x/(1+x)+1/(1+x),1)
same('product response',s.diff(x/(1+x)/(1+y),x),1/((1+y)*(1+x)**2))
same('activation vs repression bias',(x/(1+x)-y/(1+y)),(x-y)/((1+x)*(1+y)))

report = dict(problem_id="enriched-network-motif-family-nalpcbi1006855", tool="sympy-"+s.__version__, verified=True,
              source_sha256="5633ee27ed1b93357f4524ca501dd75eea9aafa249edb4613e7b5017bdd48d1e", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
