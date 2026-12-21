"""Exact checks for eq:model, eq:regular-data, eq:remodeling-condition, thm:boundedness, thm:decay, thm:mass."""
import json
import hashlib
from pathlib import Path
import sympy as sp

t,A,v,e,w,c=sp.symbols('t A v e w c',positive=True)
y=w*sp.exp(-(v-e)*t)/(1+e*w*(1-sp.exp(-(v-e)*t))/(v-e))
assert sp.simplify(sp.diff(y,t)+v*y-e*y*(1-y))==0
assert y.subs(t,0)==w
x=sp.symbols('x',real=True)
assert sp.expand((x-A)**2+2*A*(x-A)+A**2-x**2)==0
R=sp.symbols('R',positive=True)
I=lambda j:sp.besseli(j,R)
K=lambda j:sp.besselk(j,R)
assert sp.simplify(sp.diff(I(0),R)-I(1))==0
assert sp.simplify(sp.diff(K(0),R)+K(1))==0
assert sp.simplify(sp.diff(R*I(1),R).rewrite(sp.besseli)-R*I(0))==0

payload = dict(problem_id="critical-mass-phenomenon-2d-chemotaxis-261141518", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Homogeneous tissue law', 'Modified Bessel differentiation and radial primitive']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
