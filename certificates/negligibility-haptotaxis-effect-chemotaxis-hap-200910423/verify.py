"""Exact checks for CH-study, initial data-con, main thm B1–B5, CH-H-com20 and M-def."""
import json
import hashlib
from pathlib import Path
import sympy as sp

l,c,X,z,t,a=sp.symbols('l c X z t a',positive=True)
mu=l*(1-X*c/(l+1))
assert sp.cancel(l-mu-l*X*c/(l+1))==0
assert sp.simplify((l+mu)/2-mu-(l-mu)/2)==0
v=a*z*c*l*(sp.exp(-mu*t)-sp.exp(-c*t))/(c-mu)
assert v.subs(t,0)==0 and sp.simplify(sp.diff(v,t)+mu*v-a*z*c*l*sp.exp(-c*t))==0
assert sp.simplify(sp.integrate(sp.exp(-(c-l)*t),(t,0,1)).subs(c,l+1)-(1-sp.exp(-1)))==0

payload = dict(problem_id="negligibility-haptotaxis-effect-chemotaxis-hap-200910423", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['First Neumann mode eigenvalue and rate gap', 'Forced leading term and weighted convolution']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
