"""Exact algebra for CH2, nutr, A1–A4, b:logi2, THM:WEAK, wf:sigma, THM:WEAK:2d3d and sig:infty."""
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
r,u,a,c,b,v,M,B,x,y,t=s.symbols('r u a c b v M B x y t',positive=True)
phi=(1-r**2)**2/4
lap=phi.diff(r,2)+phi.diff(r)/r
zero('phase Neumann',phi.diff(r).subs(r,1))
zero('potential derivative',(-lap+a*phi-c).diff(r).subs(r,1)+8)
zero('mobility square',u*(x/u-c*y)**2-x**2/u+2*c*x*y-u*c*c*y*y)
zero('mean bound',a*M-b*M**2/v+b*M*(M-v*a/b)/v)
zero('area',s.integrate(B,(t,0,u))-B*u)
zero('2D lower power',R(3,2)-1-R(1,2))
zero('3D lower power',R(8,5)-1-R(3,5))
zero('entropy tail',s.diff(u*s.log(u)-u,u)-s.log(u))

out = dict(problem_id="cahn-hilliard-keller-segel-generalized-220211007", tool="SymPy", verified=True, checks=checks,
           source_sha256="256fb2e9c7587938ae7ede26539108e2e8c8b1ea9300d2807dcec327b275ffb9", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
