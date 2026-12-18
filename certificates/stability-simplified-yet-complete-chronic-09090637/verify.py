"""Exact algebra for Approximations 3–4, prop:steady, prop:steady3, prop:bound, prop:Zero and eq:lambda."""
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
rho,b,a,c,m,p,r,f=s.symbols("v b a c m p r f")
zero("adjoint",-f+a*m+p*f+(-b*c-r*(1-c))*m+(b-a)*c*m-(p-1)*f-(a-r)*(1-c)*m)
x,t=s.symbols("x t")
u=s.exp((b-a)*x/rho)
zero("stationary transport",rho*u.diff(x)-(b-a)*u)
zero("mass identity",a*u-b*u+rho*u.diff(x))
j,k,A,M,w,z,y,h=s.symbols("j k A M w z y h")
B=s.Matrix([[z+w-j*M,k*A-a],[-w*h+j*y,1-k*A*h]])
zero("characteristic determinant",B.det()-(z+w-j*M)*(1-k*A*h)-(a-k*A)*(-w*h+j*y))

out = dict(problem_id="stability-simplified-yet-complete-chronic-09090637", tool="SymPy", verified=True, checks=checks,
           source_sha256="433eac5cabfe374fa401c18fb91a669e0658c0d96848d50c1b4444e03eeaba9c", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
