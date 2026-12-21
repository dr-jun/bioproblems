"""Exact checks for PMC3117731, Eqs 1–13, Fig 3, additional file 7."""
import json
import hashlib
from pathlib import Path
import sympy as sp

i,e,p,x,y,h,u,v,w,m,n=sp.symbols('i e p x y h u v w m n',positive=True)
def flux(a,b,c):return a*x-b*y+c*(x-y)
assert sp.expand(flux(i-h,e-h,p+h)-flux(i,e,p))==0
J=sp.Matrix([flux(i,e,p),flux(i,e,p).subs({x:u,y:v})]).jacobian((i,e,p))
assert J*sp.Matrix([-1,-1,1])==sp.zeros(2,1)
assert sp.expand(J[:,0:2].det()-(u*y-x*v))==0
f= w*x/(m+x+x**2/n)
assert sp.simplify(sp.diff(f,x)-w*(m-x**2/n)/(m+x+x**2/n)**2)==0
assert sp.cancel(1/f-(m/x+1+x/n)/w)==0

payload = dict(problem_id="systems-biology-approach-dynamic-inter-18617520509566", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Transport equivalence for arbitrary concentrations', 'Rank and exact Michaelis substrate-inhibition recovery']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
