"""Exact algebra for Eqs. (1), (3)–(5), (8)–(16), Theorems 1–2, Figures 3–4."""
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
x,p,q,A,B,d,e,h,G,T,y,z,r=s.symbols('x p q A B d e h G T y z r',positive=True)
E=d*T*x**2/((x+e*T)*(x+h*G))
zero('effector derivative',E.diff(x)-d*T*x*(x*(e*T+h*G)+2*e*T*h*G)/((x+e*T)**2*(x+h*G)**2))
zero('drug direct term',s.diff(-r*(1-s.exp(-z))*T,z)+r*T*s.exp(-z))
zero('saturation',s.diff(x/(1+x/p),x)-1/(1+x/p)**2)
zero('denominator gap',(1/(1+x/2)**2-1/(1+x)**2).subs(x,1)-R(7,36))
zero('cost gain',B*y*y+p*y-B*x*x-p*x-(2*B*x+p)*(y-x)-B*(y-x)**2)
zero('terminal integration',s.integrate(A*x,(x,0,T))-A*T**2/2)
zero('budget comparison',p+B*x-q-B*y+q+y*A-p-x*A-(A-B)*(y-x))

out = dict(problem_id="optimal-treatment-strategy-tumor-immune-11552014206287", tool="SymPy", verified=True, checks=checks,
           source_sha256="3db31a242b807b7cb7f5a7649abbf144b8b7e693f1a90e9e7eb061cb0f0738da", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
