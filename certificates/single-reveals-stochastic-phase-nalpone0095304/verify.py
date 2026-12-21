"""Exact checks for PMC3990627, Figures 4–5 and Methods dNormal and AICc."""
import json
import hashlib
from pathlib import Path
import sympy as sp

n,k,m,r=sp.symbols('n k m r',positive=True)
pen=lambda j:2*j+2*j*(j+1)/(n-j-1)
assert sp.cancel(pen(k)-2*n*k/(n-k-1))==0
assert sp.cancel(pen(k+m)-pen(k)-2*n*(n-1)*m/((n-k-1)*(n-k-m-1)))==0
P=sp.Matrix([[1,0],[0,1]])/2
Q=sp.Matrix([[0,1],[1,0]])/2
assert P*sp.ones(2,1)==Q*sp.ones(2,1) and sp.ones(1,2)*P==sp.ones(1,2)*Q
assert P[1,0]!=Q[1,0]

payload = dict(problem_id="single-reveals-stochastic-phase-nalpone0095304", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['AICc penalty gap', 'Identical marginal expression, different joint trajectories']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
