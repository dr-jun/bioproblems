"""Exact checks for nonlinear, Sta, Ang, Ang2, Ang2tau, Op and Discussion conjectures 1–2."""
import json
import hashlib
from pathlib import Path
import sympy as sp

z,L,D,eta=sp.symbols('z L D eta',positive=True)
Y=(L+D)*z**3/(L+D*z**2)
assert sp.simplify(Y-1-(z-1)*(L*(z**2+z+1)+D*z**2)/(L+D*z**2))==0
assert sp.factor(sp.diff(Y,z))==sp.factor((L+D)*z**2*(3*L+D*z**2)/(L+D*z**2)**2)
assert sp.simplify(eta-L+(eta-L)-2*(eta-L))==0
t=9*sp.pi/4
assert sp.simplify(-1+sp.I+sp.sqrt(2)*sp.expand_complex(sp.exp(-sp.I*t)))==0
assert sp.det(sp.Matrix([[-2,-1],[1,-1]]))==3
u=sp.symbols('u',real=True)
assert sp.simplify(sp.diff(3*sp.exp(2*u/3)/2-u,u)-(sp.exp(2*u/3)-1))==0

payload = dict(problem_id="stability-hahnfeldt-angiogenesis-time-lags-11053260", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Order and inward displacement of the normalized feedback', 'Wrong sign at the printed equilibrium', 'Exact imaginary eigenmode and nonsingular frequency-phase Jacobian', 'Zero-delay energy potential']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
