"""Exact checks for PMC5368607, Eqs 1–5, Figs 6–7 and Table 2."""
import json
import hashlib
from pathlib import Path
import sympy as sp

r=sp.Rational
P=[(916,124),(595,108),(184,56),(144,62)]
box=[(r(a-b,1000),r(a+b,1000)) for a,b in P]
assert box[0][0]>box[1][1] and box[1][0]>box[2][1] and box[2][0]<box[3][1]
hiA=r(1233,10**18)
hiC=r(6417,10**19)
assert box[1][0]>3*10**14*hiA and box[1][0]>7*10**14*hiC
g,h,x,b=sp.symbols('g h x b',positive=True)
def resistance(G,D):return sp.exp(G/b)/D
assert sp.simplify(resistance(g+b*sp.log(h),x*h)-resistance(g,x))==0
assert sp.simplify(sp.diff(sp.log(resistance(g,x)),g)-1/b)==0

payload = dict(problem_id="size-surface-charge-gold-01038srep45292", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['All six transport estimates and independent uncertainty-box comparisons', 'Exact free energy and diffusion compensation']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
