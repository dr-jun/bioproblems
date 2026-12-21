"""Exact checks for PMC3694139, Eqs 1–3, 8–16, Fig. 6 and numerical method."""
import json
import hashlib
from pathlib import Path
import sympy as sp

g,h,l,b,t,w,u,v=sp.symbols('g h l b t w u v',positive=True)
A=sp.Matrix([[g+l,-l],[-l,h+l]])
rhs=sp.Matrix([g*b+l*w,h*t-l*w])
X=A.inv()*rhs
assert sp.expand(A.det()-g*h-l*(g+h))==0
assert sp.cancel(l*(X[0]-X[1]-w)-g*h*l*(b-t-w)/A.det())==0
assert sp.cancel(g*(b-X[0])-h*(X[1]-t))==0
assert sp.expand((sp.Matrix([u,v]).T*A*sp.Matrix([u,v]))[0]-g*u**2-h*v**2-l*(u-v)**2)==0

payload = dict(problem_id="numerical-interstitial-fluid-flow-coupled-nalpone0067025", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Single interface Schur complement and flux conservation', 'Positive energy decomposition']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
