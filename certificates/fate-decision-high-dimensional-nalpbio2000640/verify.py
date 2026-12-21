# PMC5189937, Fig. 2 and I_C definition, S2 Appendix B, eigenmode argument
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

J=sy.Matrix([[R(1,2),1],[0,R(1,2)]])
verify('S2 rank does not imply diagonalizability',J.det()==R(1,4) and not J.is_diagonalizable(),J.eigenvects())
a,b,w=sy.symbols('a b w', real=True)
verify('stationary covariance',sy.cancel(a*b*w/(1-a*b)+w-w/(1-a*b))==0,w/(1-a*b))
Y=sy.Matrix([[1,2,4],[1,3,4],[2,4,3]])
H=sy.eye(3)-sy.ones(3)/3
verify('common gene loading vanishes under row centering',(Y+sy.Matrix([a,b,w])*sy.ones(1,3))*H==Y*H,Y*H)
U=sy.Matrix([[1,0],[0,1],[R(3,5),R(4,5)]])
verify('mean ordered pair correlation',((U*U.T).applyfunc(sy.simplify)).trace()==3 and ((U.T*sy.ones(3,1)).dot(U.T*sy.ones(3,1))-3)/6==R(7,15),R(7,15))

payload = dict(problem_id='fate-decision-high-dimensional-nalpbio2000640', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "b3e4d07397f4cd41a51580d3df8ae4f4caf7cbc2083cd57f6a12296848484b89"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
