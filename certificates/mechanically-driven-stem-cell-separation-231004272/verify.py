"""Exact checks for Stem cell interaction, Fig. TwoSCRDF and TwoSCbetaV0."""
import json
import hashlib
from pathlib import Path
import sympy as sp

x,r,b,A,q=sp.symbols('x r b A q',positive=True)
assert sp.Heaviside(1-2)*sp.Heaviside(2-3)==0
assert sp.Heaviside(2-1)*sp.Heaviside(3-2)==1
F=sp.pi*x**2-4*(x**2*sp.acos(b/x)-b*sp.sqrt(x**2-b**2))
assert sp.simplify(F.subs(x,b)-sp.pi*b**2)==0
assert sp.simplify(F.subs(x,sp.sqrt(2)*b)-4*b**2)==0
assert sp.simplify(sp.diff(F,x)-2*x*(sp.pi-4*sp.acos(b/x)))==0
Y=[-A*q**i for i in range(3)]
assert sp.cancel((Y[2]-Y[1])/(Y[1]-Y[0]))==q

payload = dict(problem_id="mechanically-driven-stem-cell-separation-231004272", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Reversed Heaviside test', 'Clipping at face and corner', 'Three-distance exponential inversion']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
