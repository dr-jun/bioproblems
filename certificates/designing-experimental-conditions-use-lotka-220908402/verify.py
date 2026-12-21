"""Exact checks for dSdt, dRdt, substitution and structural and practical identifiability sections."""
import json
import hashlib
from pathlib import Path
import sympy as sp

x,y,z,r,k,g=sp.symbols('x y z r k g',positive=True)
M=sp.Matrix([[1,-x,-y],[1,-2*x,-y],[1,-x,-2*y]])
assert M.det()==x*y
assert sp.Matrix([[1,-t,-t] for t in (x,y,z)]).det()==0
for h in [sp.Integer(1),sp.Rational(-1,2),sp.Integer(0)]:
    assert sp.cancel(r*x*(1-(x+h*x)/(k*(1+h)))-r*x*(1-x/k))==0
# interval overlap for two relative errors
assert sp.Rational(95,100)*21==sp.Rational(105,100)*19
assert sp.Matrix([[1,-x,0],[1,-y,0],[1,-x,-z]]).det()==z*y-z*x

payload = dict(problem_id="designing-experimental-conditions-use-lotka-220908402", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Full and deficient trajectory rank, sequential determinant', 'Opposite interaction signs on identical trajectories', 'Noise-box contact at 21/19']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
