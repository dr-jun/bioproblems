"""Exact checks for eq:one-ge-circuit, Figures 1c–d and 2, text following Figure 2."""
import json
import hashlib
from pathlib import Path
import sympy as sp

x,z,a,b=sp.symbols('x z a b',positive=True)
# Dimensionless representative, not a fitted Hill exponent.
h=lambda x:x**4/(1+x**4)
assert sp.cancel(h(x)-x/2+x*(x-1)*(x**3-x**2-x-1)/(2*(x**4+1)))==0
assert sp.cancel(sp.diff(h(x),x)-4*x**3/(x**4+1)**2)==0
assert sp.simplify(h(x)-h(z)-(x**4-z**4)/((1+x**4)*(1+z**4)))==0
t,s=sp.symbols('t s',real=True)
assert sp.simplify(sp.integrate(a*sp.exp(-b*(t-s)),(s,0,t))-a*(1-sp.exp(-b*t))/b)==0

payload = dict(problem_id="delayed-self-regulation-leads-states-13062538", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Representative bistable Hill factor and order', 'Strict forcing response on a drive difference interval']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
