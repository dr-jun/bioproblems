"""Exact checks for PMC5000745, Table 1, Eqs 1–5, Figs 7–10."""
import json
import hashlib
from pathlib import Path
import sympy as sp

from sympy import Rational as R
j=[9571,8737,7464,7005,16125,17064]
e=[10000,9129,7798,7319,16848,17828]
for a,b in zip(j,e):
 lo=R(2*a-1,2*j[0]+1);hi=R(2*a+1,2*j[0]-1)
 assert lo<=R(2*b+1,20000) and hi>=R(2*b-1,20000)
assert max(j[1:4])<j[0]<min(j[4:])
c=R(54,100)+R(19,100)*R(j[0]-j[3],j[4]-j[3])
assert R(593,1000)<c<R(594,1000)
x=sp.symbols('c0:8')
q=[(10*x[k]+sum(x[:k]))/R(785,1000) for k in range(8)]
y=[]
for k in range(8):y.append(sp.expand((R(785,1000)*q[k]-sum(y))/10))
assert y==list(x)
assert all(sp.expand(R(785,1000)*(q[k]-q[k-1])-10*x[k]+9*x[k-1])==0 for k in range(1,8))

payload = dict(problem_id="concentrations-transdermal-permeation-90ijms17081349", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['All Table 1 enhancement signs and rounding consistency', 'Conditional crossing and exact inverse of eight samples']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
