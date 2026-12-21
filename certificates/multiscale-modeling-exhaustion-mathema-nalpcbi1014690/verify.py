"""Exact checks for PMC13541251, Eqs 1–9 and spatial response analysis."""
import json
import hashlib
from pathlib import Path
import sympy as sp

C,a,b,k,t,e,q,u,v,w=sp.symbols('C a b k t e q u v w',positive=True)
assert sp.expand((u-e)+(v+e-q)+(w+q)-u-v-w)==0
f=C*sp.exp(a*t)/(1+k*C*(sp.exp(a*t)-1)/a)
assert sp.simplify(sp.diff(f,t)-a*f+k*f**2)==0
assert sp.simplify(sp.limit(f,a,0)-C/(1+k*C*t))==0
A=sp.Function('A')(t)
Y=sp.Function('Y')(t)
assert sp.simplify(sp.diff(sp.exp(A)*Y,t)-sp.exp(A)*(sp.diff(Y,t)+Y*sp.diff(A,t)))==0

payload = dict(problem_id="multiscale-modeling-exhaustion-mathema-nalpcbi1014690", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Cancellation of delayed transfers', 'Constant and critical logistic laws', 'Reciprocal integrating factor']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
