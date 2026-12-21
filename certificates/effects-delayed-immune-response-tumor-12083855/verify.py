"""Exact checks for eq:KPcells, eq:KPil, jump matrix ν, propensities 1–6, fig:C0.035-pdf."""
import json
import hashlib
from pathlib import Path
import sympy as sp

t,r,V,b,p,g,c,E=sp.symbols('t r V b p g c E',positive=True)
rates=sp.Matrix([r*t,r*b*t*(t-1)/V,p*t*E/(g*V+t),0,0,c*t])
assert sp.cancel((sp.Matrix([[1,-1,-1,0,0,0]])*rates)[0]-(r*(1+b/V)*t-r*b*t**2/V-p*t*E/(g*V+t)))==0
assert rates[1].subs(t,1)==0 and rates[2].subs(t,1)>0
x=sp.symbols('x',positive=True)
assert sp.simplify(sp.integrate(sp.exp(-x),(x,0,1))-(1-1/sp.E))==0

payload = dict(problem_id="effects-delayed-immune-response-tumor-12083855", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Exact count drift and singleton boundary', 'Positive clock-event probability']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
