# PMC10140546, Fig. 1K, Step 1 degree matrix and Steps 2–4, Eqs. 1–7
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

A=sy.Matrix([[0,1],[1,0]])
R0=(sy.eye(2)+A)/2
x,y=sy.Matrix([2,0]),sy.Matrix([0,2])
fc=lambda v:v.applyfunc(abs)
verify('printed first degree zero',sum(A[0,:1])==0 and sum(A[0,:])==1,A)
verify('idempotent averaging',R0**2==R0 and R0*x==R0*y,R0*x)
verify('same unsigned finest detail',fc((sy.eye(2)-R0)*x)==fc((sy.eye(2)-R0)*y),fc((sy.eye(2)-R0)*x))
verify('vanishing higher details',all((R0**(2**(j-1))-R0**(2**j)).is_zero_matrix for j in range(1,5)),'projection')

payload = dict(problem_id='cycle-controls-long-range-83jcb202302095', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "e9dbfda1174b83ffef0cf300044da24f3382fde2221c6b8812a09601650b3e54"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
