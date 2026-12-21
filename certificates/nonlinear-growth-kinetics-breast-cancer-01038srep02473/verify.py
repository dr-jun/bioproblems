# PMC3747506, Eqs. 1–3, Fig. 1c, Results paragraph on the steady-state plateau
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

a,b,c,d,e,x,y,z=sy.symbols('a b c d e x y z',positive=True)
f=(a/(1+c*z)-b/(1+e*z))/(1+x*z)-d
poly=a*(1+e*z)-b*(1+c*z)-d*(1+x*z)*(1+c*z)*(1+e*z)
verify('all feedback denominators cleared',sy.cancel(f*(1+x*z)*(1+c*z)*(1+e*z)-poly)==0,sy.expand(poly))
verify('curvature',sy.expand(sy.diff(poly,z,2)+2*d*(x*c+x*e+c*e+3*x*c*e*z))==0,sy.diff(poly,z,2))
# p=1/2, q=1/4, v=1 at both stages; d0=1/4
M=lambda h:sy.Matrix([[0,0,0],[R(3,4),R(1,4)-h,0],[0,R(3,4),-1]])
P=sy.Matrix([4,12,9])
verify('plateau refutes strict printed inequality',M(R(1,2))*P==sy.zeros(3,1) and M(R(1,8))*P!=sy.zeros(3,1),P.T)

payload = dict(problem_id='nonlinear-growth-kinetics-breast-cancer-01038srep02473', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "a1f0468e5013060d2274c889cb9d2e15ea9137b407e7a3ff217f0967ad5b52c6"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
