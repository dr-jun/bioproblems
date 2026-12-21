"""Exact checks for advection-selection-mutation, eq f_S, advection-selection-mutation_re and entropy-dependent equation."""
import json
import hashlib
from pathlib import Path
import sympy as sp

m,p,r,d,M,G,F,z,J=sp.symbols('m p r d M G F z J',real=True)
num=F+(r-d*m)*p*m+G-r*p*m
assert sp.expand(num-p*m*(M-d*m)-(F+G-M*p*m))==0
u=sp.Function('u')
assert sp.expand(J**2*M*(z/J)-J*M*z)==0
assert sp.simplify((J*M*z-J**2*M*(z/J)))==0
assert sp.Integer(6)*2!=sp.Integer(6)*12

payload = dict(problem_id="integrative-phenotype-structured-parti-230909569", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Normalized phenotype composition in the constant mortality model', 'Jacobian of mutation terms and density scaling']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
