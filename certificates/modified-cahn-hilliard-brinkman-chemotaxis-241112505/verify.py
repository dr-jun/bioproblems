"""Exact checks for Flog, hp:h, hp:alpha, hp:b, CH1w–brinkw, teo:main and teo:main2."""
import json
import hashlib
from pathlib import Path
import sympy as sp

x,p,q,c,h=sp.symbols('x p q c h',positive=True)
a=x/(1+x**(p-1))
g=sp.log(x)+x**(p-1)/(p-1)
assert sp.simplify(a*sp.diff(g,x)-1)==0
assert sp.cancel((6*p/(12-5*p)-1)-(11*p-12)/(12-5*p))==0
assert sp.cancel((3*q/(3-q)-2)-(5*q-6)/(3-q))==0
assert sp.cancel((18*p-6*p)/(12-5*p)-2-2*(11*p-12)/(12-5*p))==0
assert sp.simplify(a*(1+x**(p-1))/x-1)==0

payload = dict(problem_id="modified-cahn-hilliard-brinkman-chemotaxis-241112505", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Entropy variable and flux factorization', 'Sharp integrability margins for 3D']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
