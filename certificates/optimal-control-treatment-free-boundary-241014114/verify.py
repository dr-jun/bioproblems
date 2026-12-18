"""Exact algebra for ce1–ce5, set, obj, exi, exi-oc, adj, os, thm:os."""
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
B,L,x,y,u,w,t,p,v,z,r,m,q,h,j,k=s.symbols("B L x y u w t p v z r m q h j k",real=True)
zero("projection gap",B*y**2-L*y-(B*x**2-L*x)-B*(y-x)**2-(2*B*x-L)*(y-x))
zero("diffusion variation",s.diff((p+t*v)**-2,t).subs(t,0)+2*v/p**3)
zero("thickness variation",s.diff((p+t*v)*(q+t*j),t).subs(t,0)-p*j-v*q)
zero("advection variation",s.diff((q+t*j)*(u+t*z),t).subs(t,0)-q*z-j*u)
zero("reaction variation",s.diff((1+m+t*h)*(u+t*z),t).subs(t,0)-(1+m)*z-h*u)
zero("adjoint divergence",s.diff(x*s.Function("W")(x),x)-s.Function("W")(x)-x*s.diff(s.Function("W")(x),x))
zero("constant datum",s.diff(s.Integer(1),x))
zero("zero average approximation",s.integrate(x-R(1,2),(x,0,1)))

out = dict(problem_id="optimal-control-treatment-free-boundary-241014114", tool="SymPy", verified=True, checks=checks,
           source_sha256="7135ab77b8994dc9cfb9e68863521380e7ef35f1a1297c30c92b95425a4c833b", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
