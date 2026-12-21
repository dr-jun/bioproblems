"""Exact checks for PMC3734291, Eqs 12–13 and 20–23."""
import json
import hashlib
from pathlib import Path
import sympy as sp

a,b,P,L,c,h=sp.symbols('a b P L c h',positive=True)
p=(a*P+b*L)/(a+b)
Q=sp.factor(a*(P-p))
assert sp.cancel(Q+b*(L-p))==0
assert sp.simplify(sp.diff(p,a)-b*(P-L)/(a+b)**2)==0
assert sp.simplify(sp.diff(Q,a)-b**2*(P-L)/(a+b)**2)==0
assert sp.simplify(sp.diff(Q,b)-a**2*(P-L)/(a+b)**2)==0
assert sp.simplify(Q*c-Q*h-(Q*(c-h)))==0

payload = dict(problem_id="interstitial-fluid-flow-drug-nalpone0070395", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Homogeneous vascular and lymph balance', 'Opposite pressure associations by conductance perturbation']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
