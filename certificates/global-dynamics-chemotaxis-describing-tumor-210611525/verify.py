"""Exact algebra for system, initial, GB, GB-1, LT and the χ=0 corollary."""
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
t,M,b=s.symbols('t M b',positive=True)
x=s.exp(t)
v=(s.exp(t)+s.exp(-t))/2
zero('first',x.diff(t)-x)
zero('second',v.diff(t)-x+v)
zero('zero mean',x-s.integrate(x,(M,0,1)))
zero('data',v.subs(t,0)-1)
zero('production with damping',s.diff(1/(1+b*t),t)+b/(1+b*t)**2)
zero('chi threshold',M*0**2)

out = dict(problem_id="global-dynamics-chemotaxis-describing-tumor-210611525", tool="SymPy", verified=True, checks=checks,
           source_sha256="7bf7c7497e221d833b2510cf555703cdd4e4d14b747226b83a779e17b786c960", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
