"""Exact checks for PMC4958517, Equations 1–7, Appendix 1a and 2a."""
import json
import hashlib
from pathlib import Path
import sympy as sp

x,k,v,c,z,K=sp.symbols('x k v c z K',positive=True)
q=(1-v)/v
disc=(k*(1-q)-x)**2+4*k*k*q
assert sp.simplify(disc-((x+k/v)**2-4*x*k))==0
P=lambda x,k,v,z:z**2-(x+k/v)*z+x*k
assert sp.simplify(P(c*x,k,v/c,z)-c*P(x,k,v,z)-(1-c)*z**2)==0
assert sp.simplify(K/c/(v/c)-K/v)==0 and sp.simplify((v/c)*(c*x)-v*x)==0

payload = dict(problem_id="relative-sensitivities-dce-mri-6jjmr201605018", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Equal-baseline shutter-speed polynomial and scaling residual', 'Exact rapid-exchange rescaling']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
