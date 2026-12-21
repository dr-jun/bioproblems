"""Exact checks for PMC4104113, ufd1, Figs 2, 4 and 5."""
import json
import hashlib
from pathlib import Path
import sympy as sp

z,r,b,u,v,w=sp.symbols('z r b u v w',positive=True)
G=(1+b*(1-z))**(-r)
assert G.subs(z,1)==1
assert sp.simplify(G.diff(z).subs(z,1)-r*b)==0
assert sp.simplify((G.diff(z,2)+G.diff(z)-G.diff(z)**2).subs(z,1)-r*b*(1+b))==0
assert sp.expand(w*u**2+(1-w)*v**2-(w*u+(1-w)*v)**2-w*(1-w)*(u-v)**2)==0
a,c,t=sp.symbols('a c t',positive=True)
Q=sp.Matrix([[-a,a],[c,-c]])
pi=sp.Matrix([[c,a]])/(a+c)
assert pi*Q==sp.zeros(1,2)
assert pi*(t*Q)==sp.zeros(1,2)
assert (Q*Q+(a+c)*Q).expand()==sp.zeros(2)

payload = dict(problem_id="dynamic-heterogeneity-dna-methylation-olcel201406029", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Negative binomial generating function moments', 'Between-state variance identity', 'Common time scaling preserves static law but changes relaxation']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
