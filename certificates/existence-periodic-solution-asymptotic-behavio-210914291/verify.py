"""Exact algebra for LaTeX labels 1.13–1.155, thm:1.1a′, thm:1.1′, thm:1.2 and 1.17."""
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
r,y,p,m,b=s.symbols("r y p m b", positive=True)
u=p*s.cosh(y)/s.cosh(r)
v=m*b*(y**2-r**2)/2+m*(p-u)
zero("nutrient",u.diff(y,2)-u)
zero("pressure",-v.diff(y,2)-m*(u-b))
zero("edge",v.subs(y,r))
zero("velocity",-v.diff(y).subs(y,r)-m*(p*s.sinh(r)/s.cosh(r)-b*r))
zero("centre flux",u.diff(y).subs(y,0)**2+v.diff(y).subs(y,0)**2)
zero("ratio numerator derivative",s.diff(r/s.cosh(r)**2-s.tanh(r),r).rewrite(s.exp).simplify()+ (2*r*s.sinh(r)/s.cosh(r)**3).rewrite(s.exp))
zero("multiplier exponent integrand",s.limit(m*(p*s.tanh(r)/r-b),r,0)-m*(p-b))
zero("critical cubic",s.limit((s.tanh(r)-r)/r**3,r,0)+R(1,3))

out = dict(problem_id="existence-periodic-solution-asymptotic-behavio-210914291", tool="SymPy", verified=True, checks=checks,
           source_sha256="13b01354714a434ea1494a2aad4fd77a386376b0e6c7ac0ae88c6b4cbf3de473", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
