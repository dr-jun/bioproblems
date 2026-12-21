"""Exact checks for eqs tonga, cip, zumpa and dinamite, Branching process models and correlations."""
import json
import hashlib
from pathlib import Path
import sympy as sp

m,a,g,y,u,s=sp.symbols('m a g y u s',positive=True)
F=(1-y)/(s*(1-m*y))
assert sp.cancel(F-1/s-(m-1)*y/(s*(1-m*y)))==0
for k in range(1,7):
 H=1-sp.exp(-u)*sum(u**i/sp.factorial(i) for i in range(k))
 assert H.subs(u,0)==0 and sp.simplify(sp.diff(H,u)-sp.exp(-u)*u**(k-1)/sp.factorial(k-1))==0
assert sp.simplify(F.subs({m:2,y:g/(2*(s+g))})-(1/s+g/(2*s**2)))==0
assert sp.cancel((m-1)*a/(1-m*a)+1-(1-a)/(1-m*a))==0

payload = dict(problem_id="lineage-topology-replication-kinetics-cell-250421818", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Renewal transform and Erlang coefficients', 'Critical limit at zero dead time and subcritical mass']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
