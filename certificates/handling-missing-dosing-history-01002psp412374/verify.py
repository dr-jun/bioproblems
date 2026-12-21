"""Exact checks for PMC6363138, Methods, MDM and CIM, displayed equations 2–6."""
import json
import hashlib
from pathlib import Path
import sympy as sp

k,a,t,V=sp.symbols('k a t V',positive=True)
G,X=sp.symbols('G X',nonnegative=True)
D=a*(sp.exp(-k*t)-sp.exp(-a*t))/(a-k)
F=X*sp.exp(-k*t)+G*D
assert sp.simplify(sp.diff(F,t)+k*F-a*G*sp.exp(-a*t))==0
assert sp.simplify(sp.limit(D,a,k)-k*t*sp.exp(-k*t))==0
assert sp.simplify(F.subs(t,0)-X)==0
O=sp.Matrix([[0,1/V],[D/V,sp.exp(-k*t)/V]])
assert sp.simplify(O.det()+D/V**2)==0
assert sp.simplify(F.subs(t,0).diff(G))==0

payload = dict(problem_id="handling-missing-dosing-history-01002psp412374", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Oral state propagation and repeated rate', 'Observation determinant']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
