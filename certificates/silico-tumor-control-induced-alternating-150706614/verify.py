"""Exact algebra for eq:TE_1, eq:TE_2, tab:params, Figs. 1–2 and perturbation example."""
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
R0,g,a,h,v,E,c,x,K,r,p,b=s.symbols("R g a h v E c x K r p b",positive=True)
L=R0**3/(K+R0**3)
H=1+R0**p
P=(R(37,100)-r*L)*H+R0**3/100
zero("elasticity",R0*L.diff(R0)-3*L*(1-L))
zero("large branch",R0*P.diff(R0)-2*P-(R0**3/100+(R(37,100)-r*L)*(p*(H-1)-2*H)-3*r*L*(1-L)*H))
zero("effector residual",(13000-P/H*E).subs(E,g*H/c)-(13000-P*g/c))
zero("penetration",R0**(-p)/(1+R0**(-p))-1/H)
zero("small nutrient",s.limit((x*s.cosh(x)-s.sinh(x))/(x**2*s.sinh(x)),x,0)-R(1,3))
zero("derivative",s.simplify(s.diff(s.coth(x)-1/x,x)-1/x**2+1/s.sinh(x)**2))
check("small excluded",R(2,5)*(R(37,100)*11+10)<390)
check("large sign",R(57,100)*1000/(1000+R(272,100))>R(37,100))
check("loss bound",3*R(3,5)*R(272,100)*11/1000<1)
check("source product",R(3,100)*13000==390)

out = dict(problem_id="silico-tumor-control-induced-alternating-150706614", tool="SymPy", verified=True, checks=checks,
           source_sha256="3f9b7af1a8889c7c90f744cadcb8fe1e0ec99a7f94e2ef7eb1f66b1941e4c8de", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
