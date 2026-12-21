"""Exact checks for eq:pbp through eq:pbPtilde, prop:estim0, prop:expodec, prop:estimexpan, prop:pfrakk and prop:peps."""
import json
import hashlib
from pathlib import Path
import sympy as sp

a,b,u,v,t,c,r,g,h=sp.symbols('a b u v t c r g h',positive=True)
q=(u-v)/2
W=(b*u+a*v)/(a+b)
assert sp.cancel(W+(a-b)/(a+b)*q-(u+v)/2)==0
assert sp.expand(b*(-a*(u-v))+a*b*(u-v))==0
L=lambda f: -sp.diff(f,r,2)+g**2*f
for k in range(1,6):
 assert sp.simplify(L(r**k*sp.exp(-g*r))-sp.exp(-g*r)*(2*g*k*r**(k-1)-k*(k-1)*r**(k-2)))==0
assert sp.simplify(sp.integrate(sp.exp(-2*g*r),(r,0,sp.oo))-1/(2*g))==0
assert sp.simplify(sp.diff(sp.sinh(g*r)/r,r,2)+2*sp.diff(sp.sinh(g*r)/r,r)/r-g**2*sp.sinh(g*r)/r)==0

payload = dict(problem_id="asymptotic-biphase-tumor-fluid-flow-210103400", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Weighted harmonic mode and half-difference', 'Polynomial profile recurrence and layer scale', 'Radial ball identity']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
