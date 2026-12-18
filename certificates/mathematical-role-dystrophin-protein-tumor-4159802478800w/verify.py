"""Exact algebra for Eqs. (1)–(9), stability and bifurcation sections."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = {}

def check(name, condition):
    if not bool(condition) or name in checks:
        raise ValueError(name)
    checks[name] = True

def zero(name, value):
    check(name, s.cancel(value) == 0)

R = s.Rational
k,l,r,K,f,T,D,z=s.symbols("k l r K f T D z")
X=s.Matrix([-k*T-l*D,T*(r*(1-T/K)-f*D)])
J=X.jacobian([D,T])
P=r*l-K*f*k
eq={T:K*r*l/P,D:-K*r*k/P}
for i,y in enumerate(X):zero(f"branch balance {i}",y.subs(eq))
zero("determinant",J.det().subs(eq)-r*l)
zero("trace",J.trace().subs(eq)+l+r**2*l/P)
zero("saddle",J.det().subs({D:0,T:0})+l*r)
zero("correction",(s.eye(2)*z-J).det()-((z+l)*(z-J[1,1])-k*f*T))
zero("false threshold",J.det().subs(eq).subs(f,-r*l/(K*k))-r*l)
zero("crossing",J.trace().subs(eq).subs(f,(r*l+r**2)/(K*k)))
zero("trace derivative",s.diff(J.trace().subs(eq),f)+r**2*l*K*k/P**2)

out = dict(problem_id="mathematical-role-dystrophin-protein-tumor-4159802478800w", tool="SymPy", verified=True, checks=checks,
           source_sha256="7242a472025cbc541eab261b93dd7a631a2ad02176ee0d1b90be8df99d3ed76b", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
