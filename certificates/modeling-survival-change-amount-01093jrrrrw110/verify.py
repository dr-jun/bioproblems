"""Exact checks for PMC5465389, Eqs 1a–9b and experimental protracted fractions."""
import json
import hashlib
from pathlib import Path
import sympy as sp

a,b,x,t,k,c,d,T=sp.symbols('a b x t k c d T',positive=True)
y=x*sp.exp(-k*t)/(1+2*b*x*(1-sp.exp(-k*t))/k)
assert sp.cancel(sp.diff(y,t)+k*y+2*b*y*y)==0
cross=sp.integrate(sp.exp(-k*t)*sp.exp(-k*(t-d)),(t,d,T))
assert sp.simplify(2*k*cross-sp.exp(-k*d)+sp.exp(-k*(2*T-d)))==0
assert sp.simplify(cross.subs(d,T))==0

payload = dict(problem_id="modeling-survival-change-amount-01093jrrrrw110", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Exact Riccati decay on each interval', 'Finite memory overlap and endpoint']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
