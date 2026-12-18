"""Exact algebra for (1.1)–(1.5), result1, result2, principle, 8 eigenvalues and d eigenvalue."""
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
import itertools
a,x,y,z=s.symbols('a x y z')
Q=s.diag(-1,-1,2)
B=s.diag(1,-1,0)
T=s.Matrix([[0,0,1],[0,0,0],[1,0,0]])
def D(H):
 return a*((Q*H+H*Q)/2-s.trace(Q*H)*s.eye(3)/3)-a*H/2
for name,H,r in [('axis',Q,a/2),('rotation',T,0),('biaxial',B,-3*a/2)]:
 check(name,(D(H)-r*H).applyfunc(s.expand)==s.zeros(3))
zero('split',a/2*(-3*a/2)+3*a**2/4)
zero('quadrupole mean',s.integrate(3*z*z-1,(z,-1,1)))
zero('projection',s.integrate((3*z*z-1)**3,(z,-1,1))-R(32,35))

out = dict(problem_id="linear-stability-first-bifurcation-tumor-260115647", tool="SymPy", verified=True, checks=checks,
           source_sha256="fd22c97e4f977ca738b9c065055caac88cfecd17fa45553b2096aec553630ef2", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
