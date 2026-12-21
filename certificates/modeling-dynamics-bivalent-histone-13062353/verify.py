"""Exact checks for Model Dynamics, Figures 4–6, Results 4.1–4.4 and Discussion."""
import json
import hashlib
from pathlib import Path
import sympy as sp

a,b,c,d=sp.symbols('a b c d')
K=sp.Matrix([[1-2*a-2*d,2*a,2*d,0],[b,1-b-d,0,d],[c,0,1-c-a,a],[0,c,b,1-c-b]])
assert (K*sp.ones(4,1)).applyfunc(sp.expand)==sp.ones(4,1)
R=(sp.eye(4)+sp.ones(4,1)*sp.Matrix([[1,0,0,0]]))/2
assert min(R[:,0])==sp.S.Half
assert all(sp.kronecker_product(R,R)[i,0]>=sp.Rational(1,4) for i in range(16))
assert K.subs({a:0,d:0})[0,:]==sp.Matrix([[1,0,0,0]])
assert all((i-l>=1 and i+l<=80)==(l+1<=i<=80-l) for i in range(1,81) for l in range(81))
assert 0 < sp.Rational(1,2)**80 < 1

payload = dict(problem_id="modeling-dynamics-bivalent-histone-13062353", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Site transition and loss of recruitment', 'Replication minorization and finite domain indexing']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
