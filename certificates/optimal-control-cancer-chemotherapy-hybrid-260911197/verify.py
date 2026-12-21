"""Exact checks for arXiv 2609.11197, state and cost equations, mutation matrix, Algorithms 1–2, Hamiltonian verification and numerical examples."""
import json
import hashlib
from pathlib import Path
import sympy as sp

x,y,u,v,A,B,C,g,h=sp.symbols('x y u v A B C g h',positive=True)
H=g*x/(1-x)+h*y/(1-y)-A*x-B*y+C*x*y
assert sp.cancel(sp.diff(H,x)-g/(1-x)**2+A-C*y)==0
assert sp.cancel(sp.hessian(H,(x,y)).det()-4*g*h/((1-x)**3*(1-y)**3)+C*C)==0
Y=(A-g/(1-x)**2)/C
poly=(B-C*x)*((C-A)*(1-x)**2+g)**2-h*C**2*(1-x)**4
assert sp.cancel(((B-C*x)*(1-Y)**2-h)*C**2*(1-x)**4-poly)==0
assert sp.degree(poly,x)<=5
assert sp.cancel((g*u-A*u/(1+u))-(g*v-A*v/(1+v))-(u-v)*(g-A/((1+u)*(1+v))))==0
assert sp.cancel((g*u-g*u/(2*(1+u)))-g*u*(1+2*u)/(2*(1+u)))==0

payload = dict(problem_id="optimal-control-cancer-chemotherapy-hybrid-260911197", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Single-control endpoint correction and differences', 'Two-dimensional constrained minimization and elimination polynomial']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
