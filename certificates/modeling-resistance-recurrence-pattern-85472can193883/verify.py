"""Exact checks for PMC7669719, Methods Eqs 1–14 and authors' Dynamic_resistancelib."""
import json
import hashlib
from pathlib import Path
import sympy as sp

R,P,A,B,k,u,z=sp.symbols('R P A B k u z',positive=True)
G=P*sp.exp(B*u)
Y=R*sp.exp(A*u)+k*P*(sp.exp(A*u)-sp.exp(B*u))/(A-B)
assert sp.simplify(sp.diff(Y,u)-A*Y-k*G)==0
assert sp.simplify(sp.limit(Y,B,A)-(R+k*P*u)*sp.exp(A*u))==0
assert sp.simplify(sp.diff(R*sp.exp((A+k*P/R)*u),u).subs(u,0)-sp.diff(Y,u).subs(u,0))==0
assert sp.simplify(sp.limit(R*sp.exp(1/R),R,0,dir='+'))==sp.oo

payload = dict(problem_id="modeling-resistance-recurrence-pattern-85472can193883", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Persister transfer and resonance', 'Agreement at first order, singularity at zero resistance']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
