"""Exact algebra for Methods and Models, MRV definition, Table 1, Figs. 2–5."""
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
x,k,g,z,h,d,r=s.symbols("x k g z h d r",positive=True)
L=lambda x,k,z:k*x/(x+(k-x)*z)
zero("logistic identity",1/L(x,k,z)-z/x-(1-z)/k)
zero("composition",L(L(x,k,z),k,h)-L(x,k,z*h))
zero("capacity pulse",1/(k*(1-d))-1/k-d/(k*(1-d)))
zero("direct quadratic",g*k/4-x*g*(1-x/k)-g*(k-2*x)**2/(4*k))
zero("flow sensitivity",s.diff(L(x,k,z),x)-k*k*z/(x+(k-x)*z)**2)
zero("radiation sensitivity",s.diff(x*(1-g*(1-x/k)),x)-1+g-2*g*x/k)
zero("capacity sensitivity",s.diff(L(x,k,z),k)-(1-z)*x**2/(x+(k-x)*z)**2)
zero("weekly",39*r-29*h-5*(7*r-5*h)-4*(r-h))
check("first",7*11<5*24 and 11<24)
check("last",7*30>5*18 and 30>18)
check("information",s.Matrix([[14,0],[14,-R(12,5)]]).det()!=0)

out = dict(problem_id="simulating-tumor-volume-dynamics-response-jtbi2023111656", tool="SymPy", verified=True, checks=checks,
           source_sha256="3b3f1855cdcc1daa0c6c4a5c0f3f31f05fe2e9e0e673b07c95bf6a5167ef9333", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
