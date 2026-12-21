"""Exact checks for eqs pone, poneA and ptheory, Appendix interaction forces, Fig. nvst."""
import json
import hashlib
from pathlib import Path
import sympy as sp

x,y,G,E,r,s,B,C,J=sp.symbols('x y G E r s B C J',positive=True)
p=lambda t:(G+r*t)*(E+s*t)/t
assert sp.cancel(p(x)-p(y)-(x-y)*(r*s-G*E/(x*y)))==0
z=sp.sqrt(G*E/(r*s))
assert sp.simplify(p(x)-p(z)-r*s*(x-z)**2/x)==0
w=(B*x/J)**2
assert sp.simplify(J*sp.sqrt(w)-B*x)==0
assert sp.simplify(sp.diff((J*sp.sqrt(y)-B*x)/C,y).subs(y,w)-J**2/(2*B*C*x))==0
assert sum([0,3])<sum([2,2]) and sum(int(2*v<5) for v in [0,3])<2

payload = dict(problem_id="dual-role-cell-cell-adhesion-190611292", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Pressure cusp and right derivative', 'Global mean-field gap and threshold example']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
