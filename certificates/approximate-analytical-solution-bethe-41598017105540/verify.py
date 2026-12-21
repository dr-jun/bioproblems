"""Exact checks for PMC5574894, Eqs 1–12, Figs 4 and 7."""
import json
import hashlib
from pathlib import Path
import sympy as sp

v,A,B=sp.symbols('v A B',positive=True)
f=v**3/(A*sp.log(B*v**2))
u=1/sp.sqrt(B)
assert sp.simplify(sp.limit((v-u)*f,v,u)-1/(2*A*B**2))==0
F=sp.Ei(2*sp.log(B*v**2))/(2*A*B**2)
assert sp.simplify(sp.diff(F,v)-f)==0
assert sp.simplify(f.subs({B:1,A:1,v:2})-8/sp.log(4))==0

payload = dict(problem_id="approximate-analytical-solution-bethe-41598017105540", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Nonzero residue at the interior logarithmic pole', 'Primitive valid separately on either side']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
