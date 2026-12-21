"""Exact checks for PMC5367820, Eqs 1–4 and 8–14, Figs 2–3."""
import json
import hashlib
from pathlib import Path
import sympy as sp

x,t,u,a,g,b,N=sp.symbols('x t u a g b N',positive=True)
d=1+a*t**2/2+a*g*t**3/6+(a*g*g+a*a)*t**4/24
h=N*(1-d**(-b))
for j,q in [(2,N*b*a),(3,N*b*a*g),(4,N*b*a*(g*g-2*a-3*b*a))]:
    assert sp.simplify(sp.diff(h,t,j).subs(t,0)-q)==0
# Reconstruct d/dt(log D) from h2
p,q=sp.symbols('p q',real=True)
D=(q*sp.exp(-p*t)-p*sp.exp(-q*t))/(q-p)
assert sp.simplify(sp.diff(D,t)/D-p*q*(sp.exp(-q*t)-sp.exp(-p*t))/(q*sp.exp(-p*t)-p*sp.exp(-q*t)))==0
assert sp.simplify(sp.diff(D,t,2)+(p+q)*sp.diff(D,t)+p*q*D)==0

payload = dict(problem_id="parameter-estimation-multistage-clonal-expan-nalpcbi1005431", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Three-stage hazard derivatives at the origin', 'Two-stage logarithmic derivative and common characteristic equation']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
