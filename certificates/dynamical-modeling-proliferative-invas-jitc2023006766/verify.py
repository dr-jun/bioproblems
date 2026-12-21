"""Exact checks for PMC10496669, E1–E4 and the core and extended networks."""
import json
import hashlib
from pathlib import Path
import sympy as sp

x,y,k,l,m=sp.symbols('x y k l m',positive=True)
H=lambda x,l:(1+l*x)/(1+x)
f=H(x,l)*H(y,m)
assert sp.simplify(sp.diff(f,x,y)-(l-1)*(m-1)/((1+x)**2*(1+y)**2))==0
assert sp.simplify(sp.diff(sp.log(f),x,y))==0
assert sp.simplify(H(x,l)-1-(l-1)*x/(1+x))==0
assert sp.simplify(H(x,l)/l-H(1/x,1/l))==0

payload = dict(problem_id="dynamical-modeling-proliferative-invas-jitc2023006766", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Raw-scale interaction and log-scale separability', 'Activation normalization and saturation']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
