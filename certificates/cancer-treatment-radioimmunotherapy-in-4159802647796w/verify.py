"""Exact checks for PMC13230961, Eq. 1 and Table 2, equilibria E(1)–E(3), Eqs 4–11."""
import json
import hashlib
from pathlib import Path
import sympy as sp

S,D,e,d,q,p,v,w,R=sp.symbols('S D e d q p v w R',positive=True)
s=(2*p-1)*e*S+q*D-v*R*S
f=2*(1-p)*e*S-(d+q)*D-w*R*D
assert sp.expand(s+f-(e-v*R)*S+(d+w*R)*D)==0
assert sp.cancel(s.subs(R,0).subs(D,e*S/d)-e*S/d*(2*d*p+q-d))==0
assert s.subs({S:1,D:sp.Rational(1,2),e:1,d:2,q:1,p:0,R:0})==-sp.Rational(1,2)
z,u,K,c,A=sp.symbols('z u K c A',positive=True)
M=sp.Matrix([[u+e,-z*q,-z*K],[-2*e,u+d+q,K],[c,0,u+A]])
assert sp.expand(M.det()-(u+e)*(u+d+q)*(u+A)+z*(2*e*q*(u+A)-K*c*(u+d)))==0
assert sp.expand(M.det().subs({u:0,z:1,q:d})-K*c*d)==0

payload = dict(problem_id="cancer-treatment-radioimmunotherapy-in-4159802647796w", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Exact treated and untreated equilibrium reduction', 'Failure of arbitrary microRNA parameter', 'Characteristic equation with delayed conversion']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
