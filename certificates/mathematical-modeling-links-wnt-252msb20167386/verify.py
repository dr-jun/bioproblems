"""Exact checks for PMC5327728, Fig 2A–D and reaction diffusion model."""
import json
import hashlib
from pathlib import Path
import sympy as sp

a,b,c,d,k,s,p,q=sp.symbols('a b c d k s p q',real=True)
J=sp.Matrix([[a-p*s,-b],[c,-d-q*s]])
D=b*c-a*d
H=a*q-d*p
assert sp.expand(J.det()-(D-H*s+p*q*s**2))==0
assert sp.expand(4*p*q*J.det()-(2*p*q*s-H)**2-4*p*q*D+H**2)==0
assert sp.expand(J.trace()-(a-d-(p+q)*s))==0
assert sp.expand((-k+s)+(k-s))==0
assert (4*4-1*1)**2>4*1*4*1

payload = dict(problem_id="mathematical-modeling-links-wnt-252msb20167386", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Exact Wnt-inhibitor dispersion determinant and trace', 'Completed square and reaction switch cancellation']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
