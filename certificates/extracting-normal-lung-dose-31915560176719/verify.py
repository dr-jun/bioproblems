# PMC4761430, Methods §2.2–2.3, Eq. 1 and Fig. 4
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

x,d=sy.symbols('x d',positive=True)
C=sy.exp(-x); P=1-sy.exp(-2*x)
verify('differential sign',sy.diff(C,x)==-C and C.subs(x,0)==1,-sy.diff(C,x))
G=sy.integrate(C*P,(x,0,sy.oo))
verify('parts and boundary term',G==sy.integrate(C*P.diff(x),(x,0,sy.oo))==R(2,3),G)
A=sy.Matrix([[1,2,1,0],[0,1,1,2]])/4
v=A.nullspace()[0]; p=sy.Matrix([0,R(1,3),R(2,3),1])
# Preserve endpoints in a separate normalized example.
B=sy.Matrix([[1,2,2,0],[0,1,1,2]])
w=sy.Matrix([0,1,-1,0]); s=p+w/12; t=p-w/12
verify('indistinguishable alternatives',B*s==B*t and s!=t and all(j[i]<j[i+1] for j in [s,t] for i in range(3)),[s,t])

payload = dict(problem_id='extracting-normal-lung-dose-31915560176719', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "1408eeb022f237e45ffcd5b1db5c5a7c6a2a42631a62ba5cc215b3e7131c03ad"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
