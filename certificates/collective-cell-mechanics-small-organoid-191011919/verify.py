"""Exact checks for eq:energy1, eq:apicobasal_term, eq:redvol and eq:redvol_semianalytical."""
import json
import hashlib
from pathlib import Path
import sympy as sp

t,s,h,c,d,z=sp.symbols('t s h c d z',positive=True)
h0=2**sp.Rational(1,3)*s**sp.Rational(2,3)/3**sp.Rational(1,6)
E=s/h+sp.sqrt(2*sp.sqrt(3)*h)
assert sp.simplify(sp.diff(E,h).subs(h,h0))==0
assert sp.simplify((E.subs(h,t**2*h0)-E.subs(h,h0))*h0*t**2/s-(t-1)**2*(2*t+1))==0
assert sp.simplify(6*h0**sp.Rational(3,2)-2**sp.Rational(3,2)*3**sp.Rational(3,4)*s)==0
assert sp.expand(s*(1-c*h/2)*(1-d*h/2)+z*(1+c*h/2)*(1+d*h/2)-(s+z)*(1+c*d*h*h/4)-(z-s)*(c+d)*h/2)==0

payload = dict(problem_id="collective-cell-mechanics-small-organoid-191011919", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Prismatic energy and strict minimum', 'Volume coefficient and curvature expansion']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
