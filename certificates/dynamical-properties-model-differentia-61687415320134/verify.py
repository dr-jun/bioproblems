# PMC3599082, threshold ergodic set, Eqs. 3–7 and discussion of aperiodicity
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

S=sy.Matrix([[0,1],[1,0]])
A=sy.Matrix([[0,R(1,2)],[1,R(1,2)]])
for B,p in [(S,sy.Matrix([R(1,2),R(1,2)])),(A,sy.Matrix([R(1,3),R(2,3)]))]:
    verify('stationary '+str(p[0]),B*p==p and (B-sy.eye(2)).rank()==1 and sy.ones(1,2)*B==sy.ones(1,2),B.eigenvals())
verify('period two',S*S==sy.eye(2) and S!=sy.eye(2) and (S+sy.eye(2))/2==sy.ones(2)/2,S)
verify('primitive with zero diagonal',A[0,0]==0 and min(A**2)>0,A**2)

payload = dict(problem_id='dynamical-properties-model-differentia-61687415320134', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "b7f2f7d851efd99c862da02f41db88cb2cb008af6e819407081d010589c1be3d"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
