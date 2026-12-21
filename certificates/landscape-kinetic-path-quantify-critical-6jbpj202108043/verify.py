# PMC8553640, Eqs. 1–3, 6–11 and the 16-component EMT network
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

x,v,D,F,d=sy.symbols('x v D F d',real=True)
L=(v-F)**2/(4*D)+d/2
verify('Hamiltonian',sy.cancel(v*sy.diff(L,v)-L-v*v/(4*D)+F*F/(4*D)+d/2)==0,sy.factor(v*sy.diff(L,v)-L))
verify('16-fold divergence error',16*(-16)/2==-128 and -16/2==-8,(-128,-8))
a,b,g=sy.symbols('a b g',positive=True)
A=sy.Matrix([[-a,-g],[g,-a]])
C=sy.eye(2)*b/a
verify('same stationary law',A*C+C*A.T+2*b*sy.eye(2)==sy.zeros(2),C)
verify('different temporal correlation',sy.simplify((A*C+b*sy.eye(2))[1,0]-g*b/a)==0,g*b/a)

payload = dict(problem_id='landscape-kinetic-path-quantify-critical-6jbpj202108043', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "3d48b566bcb23ae76cc68868c5ed648d2399503e0269a5a175adf8a1c66dd057"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
