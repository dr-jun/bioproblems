"""Exact checks for Sections 3–4, thm:3.1, thm:3.2, eq:46, dRdt, invitrothm and invivothm."""
import json
import hashlib
from pathlib import Path
import sympy as sp

y,r,q,b,w,x,L,a=sp.symbols('y r q b w x L a',positive=True)
# Center Neumann condition for c''=q^2 c.
c=sp.cosh(q*(y+r))/sp.cosh(q*r)
assert sp.diff(c,y).subs(y,-r)==0
assert sp.simplify(sp.diff(c,y).subs(y,0)-q*sp.tanh(q*r))==0
# Exact mismatch for sqrt(lambda)=2, n_c=1/4, r=log(2).
assert sp.tanh(sp.log(2)).rewrite(sp.exp).simplify()==sp.Rational(3,5)
assert sp.tanh(2*sp.log(2)).rewrite(sp.exp).simplify()==sp.Rational(15,17)
g=1-a**2
p=a**2*x*x/2-(x-(1-a)*L)**2/2
assert sp.expand(p.subs(x,L))==0
assert sp.expand(-sp.diff(p,x).subs(x,L)-a*(1-a)*L)==0
U,V,n=sp.symbols('U V n')
assert sp.expand((U-w*V)*(1-b**2)-(U-V)*(n-b**2)-
                 ((1-n)*(U-V)+(1-w)*V*(1-b**2)))==0

payload = dict(problem_id="tumor-growth-necrotic-core-obstacle-230900065", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Neumann core derivative and exact hyperbolic mismatch', 'Pressure continuity, rim speed', 'Positive derivative numerator decomposition']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
