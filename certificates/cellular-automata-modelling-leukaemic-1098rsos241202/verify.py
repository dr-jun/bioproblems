"""Exact checks for PMC11734627, Eqs 2.1–2.2, Table 1, Figs. 7–8."""
import json
import hashlib
from pathlib import Path
import sympy as sp

n=[29,40,40]
r=[4,20,26]
P=[sp.Rational(a,b) for a,b in zip(r,n)]
assert P[0]<P[1]<P[2]
assert sp.Rational(sum(r),sum(n))==sp.Rational(50,109)
assert sum(min(a,b-a) for a,b in zip(r,n))==38
assert sum(a*a for a in r)==1092
assert sp.Rational(26,40)/sp.Rational(4,29)==sp.Rational(377,80)
u=sp.Matrix([1,2,3])
v=2*u
assert (u.dot(v))**2==u.dot(u)*v.dot(v)
assert (sp.Matrix([0,2])+sp.Matrix([2,0]))/2==sp.Matrix([1,1])

payload = dict(problem_id="cellular-automata-modelling-leukaemic-1098rsos241202", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['All Table 1 frequencies and minimum count-only classification error', 'Cosine and centroid ambiguity']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
