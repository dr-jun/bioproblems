"""Exact algebra for Eqs. (11)–(23), §§3.4–3.5 and Fig. 3."""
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
x,h,l,g,b,s0,z=s.symbols("x h l g b s0 z")
S=1+s0*x/(1+16*x*x)
F=(1-x)*(g+b*x)-l*S
P=s.cancel(F.subs({g:1,b:2,l:R(18,17),s0:R(1,2)})*(1+16*x*x))
zero("double root factor",P+(4*x-1)**2*(34*x*x+1)/17)
zero("tangent",P.diff(x).subs(x,R(1,4)))
check("nondegenerate",P.diff(x,2).subs(x,R(1,4))<0)
check("above threshold",R(18,17)>1)
J=s.Matrix([[-g-b*x,S.diff(x)-b*(1-x)/l],[-l*x,-x]])
zero("determinant",-x*F.diff(x)-J.det())
zero("trace",J.trace()+g+b*x+x)
zero("unfolding",F.diff(l)+S)
C=s.prod(x-R(i,20) for i in range(1,5))
A1,A2,A3,A4=[(-1)**i*C.expand().coeff(x,4-i) for i in range(1,5)]
Z=(A2+s.sqrt(A2**2-4*A4))/2
L=1-A1+A2-Z
u=(A1-A3/Z)/L
check("admissible four",Z>0 and L>1-A1>0 and u>0)
zero("four distinct positive roots",s.simplify(((1-x)*(1-A1+x)-L)*(Z+x*x)-L*u*Z*x+C))

out = dict(problem_id="impact-cell-exhaustion-dynamics-tumour-11538025014331", tool="SymPy", verified=True, checks=checks,
           source_sha256="75de9e21a729c48b6b1575f830dcdb399fff1fd5a0b1fcf3befd05f315cd8175", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
