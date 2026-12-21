"""Exact checks for PMC11178500, Fig. 7 and Methods Eqs 1–8."""
import json
import hashlib
from pathlib import Path
import sympy as sp

r,D,l,a,t,C,L,K=sp.symbols('r D l a t C L K',positive=True)
J=sp.besselj
assert sp.simplify(sp.expand_func(sp.diff(r*J(1,l*r),r))-l*r*J(0,l*r))==0
f=sp.exp((a-D*l**2)*t)*J(0,l*r)
assert sp.simplify(sp.expand_func(sp.diff(f,t)-D*(sp.diff(f,r,2)+sp.diff(f,r)/r)-a*f))==0
n=sp.symbols('n',positive=True)
g=1/(1+(K**(1/n)*C/L)**n)
assert sp.simplify(sp.powsimp(g-(L/C)**n/(K+(L/C)**n),force=True))==0
assert sp.simplify(C*sp.diff(g,C)+n*g*(1-g))==0

payload = dict(problem_id="etv4-is-mechanical-transducer-4155602401415w", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Radial Bessel flux primitive and eigenmode', 'Integrin substitution and logarithmic sensitivity']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
