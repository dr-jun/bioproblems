"""Independent exact checks for BiphasicLoop. J-graph definitions, syst_main, (A0), (A1), biphasic-stable, cor:summary, ex:biorxiv2."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, proposition):
    if not bool(proposition):
        raise ValueError(name)
    checks.append(name)

x,y,z,u,q=s.symbols('x y z u q',real=True)
B=y**2/(40*(1+y**2))
check('smooth slope',s.cancel(B.diff(y)-y/(20*(1+y**2)**2))==0)
J=s.Matrix([[-1,-1,0],[1,-1,1],[0,1+q,-1]])
check('determinant',s.expand((-J).det())==1-q)
gain=(-J).inv()[0,0]
check('response at both sides',[gain.subs(q,B.diff(y).subs(y,t)) for t in [-1,1]]==[s.Rational(1,81),-s.Rational(1,79)])
P=s.Matrix([[7,3,5],[3,8,7],[5,7,11]])
check('unperturbed Lyapunov equation',(J.T*P+P*J).subs(q,0)==-8*s.eye(3))
for A in [P,-(J.T*P+P*J).subs(q,s.Rational(-1,40)),-(J.T*P+P*J).subs(q,s.Rational(1,40))]:
    check('Sylvester minors '+str([A[:j,:j].det() for j in (1,2,3)]),all(A[:j,:j].det()>0 for j in (1,2,3)))
H=J.row_join(s.zeros(3,1)).col_join(s.Matrix([[1,0,0,-1]]))
check('distinct readout same gain',s.cancel((-H).inv()[3,0]-gain)==0)
check('opposite cycles and unique final incoming edge',J[0,1]*J[1,0]==-1 and J[1,2]*J[2,1]==1+q and list(H[3,:3])==[1,0,0])

result = dict(problem_id="necessary-condition-non-monotonic-dose-240313862", tool="SymPy", verified=True, checks=checks,
              source_sha256="8aaab44243433064db02d6f0c06d3145fe9e274ea6948aca743c49aad448c401")
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, sort_keys=True, indent=2)+"\n")
print(result["sha256"])
