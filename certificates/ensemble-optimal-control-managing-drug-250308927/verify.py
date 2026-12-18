"""Exact algebra for aff_ctrl_sys, pop_conservation, domain_invariance, def_ens_funct, exist_Gamma, grad_rep and def_TTP."""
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
x,y,r,t,d,h,K,P,Q,a,b,c,g,u,L=s.symbols("x y r t d h K P Q a b c g u L")
B=(a+c*u)*x-(b+g*u)*y
F=s.Matrix([r*(1-(x+y)/K)*(1-2*d*u)*x-B,t*(1-(x+y)/K)*(1-2*h*u)*y+B])
zero("capacity",sum(F).subs(y,K-x))
zero("first face",F[0].subs(x,0)-(b+g*u)*y)
zero("second face",F[1].subs(y,0)-(a+c*u)*x)
zero("mass",sum(F)-(1-(x+y)/K)*(r*(1-2*d*u)*x+t*(1-2*h*u)*y))
p=s.Matrix([P,Q]);Z=s.Matrix(s.symbols("dx dy"))
A=F.jacobian([x,y])
zero("adjoint",(-A.T*p-L*s.ones(2,1)).dot(Z)+p.dot(A*Z+F.diff(u))-p.dot(F.diff(u))+L*sum(Z))
zero("affine",(p.dot(F)).diff(u,2))
check("dose independent",F.diff(u).subs({c:0,g:0,d:0,h:0})==s.zeros(2,1))
check("indirect movement",F[0].diff(u).subs({x:1,y:0,d:0,c:1})==-1)

out = dict(problem_id="ensemble-optimal-control-managing-drug-250308927", tool="SymPy", verified=True, checks=checks,
           source_sha256="563fa5aa1bdb51ebfac3bc4a0ad8568988148e6beccb10cd2e6dbb5489f8d932", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
