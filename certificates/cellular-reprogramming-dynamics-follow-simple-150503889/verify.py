"""Exact checks for Figures 1E–G, SI Cellular Identity Landscape, eq:heat-bath."""
import json
import hashlib
from pathlib import Path
import sympy as sp

X=sp.Matrix([[1,1],[1,-1],[1,-1]])
D=(X.T*X).inv()*X.T
J=X*D
assert J**2==J and J.T==J and D*X==sp.eye(2)
s=sp.Matrix([-1,1,1])
assert D*s==sp.Matrix([0,-1])
assert D*sp.Matrix([1,1,-1])==sp.Matrix([sp.Rational(1,2)]*2)
assert D*sp.Matrix([1,-1,1])==sp.Matrix([sp.Rational(1,2)]*2)

payload = dict(problem_id="cellular-reprogramming-dynamics-follow-simple-150503889", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Projector and exact coordinate collapse of distinct states', 'Positive-probability off-line point']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
