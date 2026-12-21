"""Exact checks for Minimum Conflict-Free Row Split, Theorem thm:hard."""
import json
import hashlib
from pathlib import Path
import sympy as sp

from itertools import combinations
V=range(4)
E=list(combinations(V,2))
color=[0,1,2,2,1,0]
M=sp.zeros(7,9)
R=sp.zeros(15,9)
for j,e in enumerate(E):
    for v in e:
        M[v,j]=1
        R[3*v+color[j],j]=1
for j in range(3):
    M[4+j,6+j]=R[12+j,6+j]=1
    for v in V:
        M[v,6+j]=R[3*v+j,6+j]=1
for v in V:
    assert all(max(R[3*v+i,j] for i in range(3))==M[v,j] for j in range(9))
for i,j in combinations(range(9),2):
    assert not {(1,0),(0,1),(1,1)}<={(R[r,i],R[r,j]) for r in range(15)}
assert M[4:,:]==R[12:,:]

payload = dict(problem_id="complexity-algorithms-finding-perfect-phylogen-150607675", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Cubic K4 incidence and markers', '15-row OR certificate, all 36 pairs laminar']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
