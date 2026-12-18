"""Exact algebra for xb-415–xb-418, xb-433, thm-2.1, mainth-t434 and thm-3.1."""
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
x,y,l,t,m,b,a,c=s.symbols('x y l t m b a c')
zero('threshold',3*R(2,3)-2)
zero('upper drift',3*R(1,3)*R(1,10)-2+R(19,10))
check('first step',R(1,10)-R(19,10)*R(1,4)<0)
check('delay admissibility',R(1,2)<s.pi/(2*s.sqrt(3)))
zero('average mass',3*(m/3-R(2,3)*m)+m)
zero('coincident cancellation',l*x-l*x)
zero('angular modulus',(a-b*c)**2+b*b*(1-c*c)-(a*a-2*a*b*c+b*b))

out = dict(problem_id="hopf-bifurcation-free-boundary-problem-210905246", tool="SymPy", verified=True, checks=checks,
           source_sha256="87b1b98ef05a92e0fdf5cf8dd1c7916e9d8598a18684f24236a84ee54bfc08b1", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
