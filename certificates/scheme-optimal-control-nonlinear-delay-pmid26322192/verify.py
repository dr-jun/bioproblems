"""Exact algebra for Eqs. (1), (3)–(8), (20)."""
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
r,b,p,x,y=s.symbols('r b p x y')
u=-b*p/r
H=lambda v:r*v*v/2+b*p*v
zero('optimal',s.diff(H(x),x).subs(x,u))
zero('gap',H(y)-H(u)-r*(y-u)**2/2)
check('wrong multiplier',(r*x+b*p).subs({x:-4,b:2,p:1,r:1})!=0)
B=s.Matrix([[-1,0,0],[0,0,0],[0,-2,0],[0,0,-3]])
check('input shape',B.T.shape==(3,4))
check('state shape',(B*B.T).shape==(4,4))
A=s.Matrix([[1,0,0],[2,1,0],[0,2,1]])
zero('advanced transpose',(A.T*s.Matrix([p,x,y]))[0]-p-2*x)
check('strict normal matrix',(s.eye(3)+B.T*B).is_positive_definite)

out = dict(problem_id="scheme-optimal-control-nonlinear-delay-pmid26322192", tool="SymPy", verified=True, checks=checks,
           source_sha256="96e2d8537b15c6b2159763efcc09bf72366141a64466bc32b438f0e4ad5028be", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
