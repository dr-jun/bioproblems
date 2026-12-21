"""Exact checks for stationary, condition1, condc, linstat, thm_main and Outlook."""
import json
import hashlib
from pathlib import Path
import sympy as sp

z,d,k,m,B,T,A,C=sp.symbols('z d k m B T A C',positive=True)
s0=B/sp.cosh(d)
sig=s0*sp.cosh(z)
p=m*(B-sig)+m*T*(z**2-d**2)/2
assert sp.simplify(p.diff(z,2)+m*(sig-T))==0
assert sp.simplify(p.diff(z).subs({z:d,T:B*sp.tanh(d)/d}))==0
assert sp.simplify(p.subs(z,d))==0
q=sp.sqrt(k*k+1)
u=A*s0*sp.sinh(q*(d-z))/(q*sp.cosh(q*d))-C*B*sp.tanh(d)*sp.cosh(q*z)/sp.cosh(q*d)
assert sp.simplify(u.diff(z,2)-(1+k*k)*u)==0
assert sp.simplify(u.diff(z).subs(z,0)+A*s0)==0
assert sp.simplify(u.subs(z,d)+C*B*sp.tanh(d))==0
l,h=sp.symbols('l h')
W=(h*sp.cosh(k*z)-l*sp.cosh(k*(d-z)))/(k*sp.sinh(k*d))
assert sp.simplify(W.diff(z).subs(z,0)-l)==0
assert sp.simplify(W.diff(z).subs(z,d)-h)==0
assert sp.simplify(W.diff(z,2)-k*k*W)==0

payload = dict(problem_id="necrotic-tumor-growth-analytic-approach-11042445", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Flat field and top derivative', 'Mixed nutrient mode including both amplitudes', 'Harmonic two-flux pressure lift']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
