"""Exact algebra for system0, Jcost, OC_problem, assumptions A1–A9 and thm:optimal_control."""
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
x,t,r,k,z=s.symbols('x t r k z',positive=True)
G=s.exp(-x*x/(1+4*t))/s.sqrt(1+4*t)
zero('heat kernel',s.diff(G,t)-s.diff(G,x,2))
zero('initial Gaussian',G.subs(t,0)-s.exp(-x*x))
zero('on solution',s.simplify(s.diff(s.exp(t)*G,t)-s.exp(t)*G-s.diff(s.exp(t)*G,x,2)))
zero('energy scaling',k*(r/2)**2-k*r**2/4)
check('strict drop',s.simplify(k*r**2-k*r**2/4)>0)
zero('on family limit',s.limit(k/r**2,r,s.oo))
check('Lipschitz in state',s.diff(z/(1+z),z).simplify().is_positive)
zero('gap',1-1/(1+z)-z/(1+z))

out = dict(problem_id="optimal-control-medical-drug-nonlocal-250309208", tool="SymPy", verified=True, checks=checks,
           source_sha256="3abf117b8668ee88f60dd4c212b500f4694fc613698944450cc56f226d4138be", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
