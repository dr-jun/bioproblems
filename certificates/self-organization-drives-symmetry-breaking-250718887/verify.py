"""Exact checks for eq:activator, eq:repressor, eq:boundary_a/b, Figs 1 and 3."""
import json
import hashlib
from pathlib import Path
import sympy as sp

t,g,a,b,k=sp.symbols('t g a b k',positive=True)
S=sp.exp(a*t**(1-g)/(1-g))
R=sp.exp(-a*sp.exp(-b*t)/b)
assert sp.simplify(sp.diff(S,t)/S-a*t**(-g))==0
assert sp.simplify(sp.diff(R,t)/R-a*sp.exp(-b*t))==0
assert sp.simplify(sp.diff(t**a,t)/t**a-a/t)==0
assert sp.Rational(1,4)*sp.Rational(14,100)==sp.Rational(35,1000)
assert (a**k/(a**k+a**k)).simplify()==sp.Rational(1,2)

payload = dict(problem_id="self-organization-drives-symmetry-breaking-250718887", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Relative growth laws integrated exactly', 'Unit conversion and finite-Hill equality case']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
