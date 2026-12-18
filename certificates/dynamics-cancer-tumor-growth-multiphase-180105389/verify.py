"""Exact algebra for Eqs. (1.3)–(1.6), Theorem 3.1, Condition and Lemma 4.1, Eq. (4.2)."""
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
x,y,z=s.symbols('x y z')
F=x*(1-x-y-z)
G=y*(1-y-2*x)
H=z*(5*x/(x+1)-x-1)
at={x:R(1,2),y:0,z:R(1,2)}
zero('tumor nullcline',F.subs(at))
zero('host nullcline',G.subs(at))
zero('effector residual',H.subs(at)-R(1,12))
check('strict discriminant',(5-1-1)**2>4)
zero('corrected roots',(x+1)*H+z*(x*x-3*x+1))
u=(3-s.sqrt(5))/2
check('valid smaller root',0<u and u<1)
zero('repaired equilibrium',H.subs({x:u,z:1-u}))
zero('tumor balance',F.subs({x:u,z:1-u,y:0}))

out = dict(problem_id="dynamics-cancer-tumor-growth-multiphase-180105389", tool="SymPy", verified=True, checks=checks,
           source_sha256="570f20eda42952c02e6ccaf05226a6b191b9ca01aa8b5b1e31bf5c9b85909e8f", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
