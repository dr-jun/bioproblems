"""Exact checks for eq:angular_direction_both_pa_noise, eq:globalorderparameterP and eq:meanclustersize."""
import json
import hashlib
from pathlib import Path
import sympy as sp

N,p,q,u,v=sp.symbols('N p q u v',positive=True)
assert sp.cancel((N+q*(N**2*p-N))/N**2-((1-q)/N+q*p))==0
assert sp.cancel((u*u+v*v)/(u+v)-(u+v)/2-(u-v)**2/(2*(u+v)))==0
x=sp.symbols('x',real=True)
assert sp.integrate((1+sp.cos(x))/2,(x,0,2*sp.pi))/(2*sp.pi)==sp.S.Half

payload = dict(problem_id="formation-motile-clusters-heterogeneou-240614196", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Diagonal noise floor and two-cell random alignment', 'Cluster and cell sampling gap']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
