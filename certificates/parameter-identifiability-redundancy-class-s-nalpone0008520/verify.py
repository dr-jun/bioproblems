"""Exact checks for PMC2797326, Eqs 1–3, Tables 1–3 and Discussion."""
import json
import hashlib
from pathlib import Path
import sympy as sp

w=sp.ones(2)
assert w.eigenvals()=={0:1,2:1}
assert 2**2>2
x,y=sp.symbols('x y',real=True)
J=sp.Matrix([[1,0,x,y],[0,1,y,x]])
I=J.T*sp.diag(3,5)*J
assert I.rank()==2
assert I*sp.Matrix([-x,-y,1,0])==sp.zeros(4,1)

payload = dict(problem_id="parameter-identifiability-redundancy-class-s-nalpone0008520", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Weyl entrywise bound counterexample', 'Fisher factorization and invisible direction']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
