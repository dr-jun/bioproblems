"""Exact checks for Entropy Estimation, eq.entropy and both differentiation series."""
import json
import hashlib
from pathlib import Path
import sympy as sp

p=sp.symbols('p',positive=True)
H=-p*sp.log(p)-(1-p)*sp.log(1-p)
assert sp.simplify(sp.diff(H,p,2)+1/(p*(1-p)))==0
assert sp.simplify(4*(H.subs(p,sp.Rational(1,2))-H.subs(p,sp.Rational(1,4)))-sp.log(sp.Rational(27,16)))==0
assert sp.limit(H,p,0,dir='+')==sp.limit(H,p,1,dir='-')==0

payload = dict(problem_id="haematopietic-stem-cells-entropic-landscapes-171207870", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Strict concavity and endpoints', 'Nested expression support entropy gap']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
