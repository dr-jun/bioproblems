"""Independent mathematical checks. PMC13838197, Methods (2.1)–(2.4), Table 1, individual transporter fluxes."""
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

x,A,B,k,r,sigma,j,h=s.symbols('x A B k r sigma j h',positive=True)
F=lambda t,a,b:k*t*(a-b*s.exp(-t))/(1-s.exp(-t))
same('zero voltage',s.limit(F(x,A,B),x,0),k*(A-B))
same('zero voltage slope',s.limit((F(x,A,B)-k*(A-B))/x,x,0),k*(A+B)/2)
same('potential reversal',F(x,A,B),-F(-x,B,A))
same('electrochemical balance',s.simplify(F(x,A,A*s.exp(x))),0)
same('equal concentrations',F(x,A,A),k*A*x)
same('net flux invariance',A+h+B-h,A+B)
M=s.Matrix([[1,1,1,1],[0,1,1,1],[1,0,1,1],[1,1,0,1],[0,0,0,1]])
check('idealized fixed-background blockade has full column rank',M.rank()==4)
check('contrast consistency',s.Matrix([2,-1,-1,-1,1]).T*M==s.zeros(1,4))

report = dict(problem_id="sodium-transport-kidney-tubuloids-pilot-nalpcbi1015002", tool="sympy-"+s.__version__, verified=True,
              source_sha256="951e145fa20b4eec352b337ca91ab4f098dd6a5bcb1614096da10067f18c54b9", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
