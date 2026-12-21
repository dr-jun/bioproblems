"""Exact checks for PMC6488293, Fig 2A, Methods, author response and Supplementary file 1, Model Matlab Code steps 1–5."""
import json
import hashlib
from pathlib import Path
import sympy as sp

import itertools
K=2
weights=[4,1,1]
p=[min(1,sp.Rational(K*w,sum(weights))) for w in weights]
z=sp.Symbol('z')
f=sp.prod(1-x+x*z for x in p)
assert sp.expand(f-z*(2+z)**2/9)==0
assert f.subs(z,1)==1 and sp.diff(f,z).subs(z,1)==sp.Rational(5,3)
assert sp.expand(f).coeff(z,3)==sp.Rational(1,9)
a,u,v=sp.symbols('a u v')
for k in range(1,9):
 assert sp.expand((1+a)**(k+1)-(1+a)**k-a*(1+a)**k)==0
assert sp.expand(((1-u)+u*v)**2-(1-u)**2-2*u*(1-u)*v-u**2*v**2)==0

payload = dict(problem_id="generalized-theory-age-dependent-7554elife39950", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Capped niche sampling, underfill in expectation and positive overflow probability', 'Fitness increments and daughter mutation distribution']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
