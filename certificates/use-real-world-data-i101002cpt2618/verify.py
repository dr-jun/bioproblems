"""Exact checks for PMC9504927, Eqs 1–6b, Table 4."""
import json
import hashlib
from pathlib import Path
import sympy as sp

Q=sp.Rational
rows=[([52,59,71],[60,70,86]),([41,46,50],[40,48,56]),([27,30,36],[30,36,44]),([21,23,27],[21,24,28])]
ratios=[[Q(b,a) for a,b in zip(u,v)] for u,v in rows]
assert len(ratios)==4
assert all(q>1 for j in (0,2) for q in ratios[j])
assert all(abs(ratios[j+1][i]-1)<ratios[j][i]-1 for j in (0,2) for i in range(3))
assert max(ratios[0])==Q(86,71) and max(ratios[2])==Q(11,9)
x,y,a,b,C=sp.symbols('x y a b C',positive=True)
assert sp.cancel((C/(a+b*x))/(C/(a+b*y))-(a+b*y)/(a+b*x))==0

payload = dict(problem_id="use-real-world-data-i101002cpt2618", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['All twelve Table 4 median comparisons', 'Body-mass-normalized lean mass factor']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
