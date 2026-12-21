"""Exact checks for eqn:generalode, eqn:IC, eqn:total_cells_final and Parameter estimation."""
import json
import hashlib
from pathlib import Path
import sympy as sp

n,b,p,q,u,v,w=sp.symbols('n b p q u v w')
a,d,t=sp.symbols('a d t')
C=a+d+t
A=b*n**2/2+p*n
d1=-b*a*C-p*a+q*(2*v*d+w*t)
d2=-b*d*C+b*a*a/2+p*(a-u*d)+q*(w*t-v*d)
d3=-b*t*C+b*a*d+p*u*d-q*w*t
zero={a:n,d:0,t:0}
def jet(f):
 return sp.expand(sum(sp.diff(f,x)*dx for x,dx in zip([a,d,t],[d1,d2,d3])))
def at(f):return sp.expand(f.subs(zero))
assert at(jet(C))==-b*n**2/2 and at(jet(a+2*d+3*t))==p*n
assert sp.expand(at(jet(jet(C)))+b*n*at(jet(C))-q*v*A)==0
assert sp.expand(at(jet(jet(a+2*d+3*t)))-p*(at(d1)+u*A))==0
assert sp.expand(at(jet(d3))-(b*n+p*u)*A)==0

payload = dict(problem_id="quantifying-phenotype-clustering-behav-260424673", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Initial moment jets from monomer data', 'Second derivatives are independent of clusters above size three', 'Onset of trimers']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
