"""Exact checks for Hierarchical ODE, OTP, toxicity modeling, Appendix toxlin and odelin."""
import json
import hashlib
from pathlib import Path
import sympy as sp

from itertools import product
def orig(y,j): return min(3000,y+[2000,-350,-300,-250][j])
def fixed(y,j): return min(3000,y+2000-[0,2350,2300,2250][j])
for y in (1000,1250,1300,1350,3000):
    for j in range(4):assert orig(y,j)==fixed(y,j)
y=3000
for j in [1,1,1,1,2]:
    y=orig(y,j)
    assert y>=1000
assert y==1300 and orig(y,1)==950 and min(3000,y+2000-350)==2950
# Two mutations of the same layer with distinct counts.
X=sp.Matrix([[1,2],[1,2],[1,2],[1,2]])
assert sum(X)==12 and 2*sum(X[:,0])==8
r,t=sp.symbols('r t',positive=True)
A=sp.Matrix([[-r,0],[1,-r]])
E=sp.exp(-r*t)*sp.Matrix([[1,0],[t,1]])
assert E.diff(t)==A*E and E.subs(t,0)==sp.eye(2)

payload = dict(problem_id="optimized-treatment-schedules-chronic-myeloid-160404913", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Reachable ANC false-feasibility witness, corrected one-hot formula incl equality', 'Objective index check', 'Equal-rate cascade, no spectral division']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
