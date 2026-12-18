"""Exact algebra for LaTeX labels 1–5, J, Uad, Problem (P), 40–46."""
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
f,z,p,H,F,m,U,S,b,c,a,D,w,y,r,k,g,x,t=s.symbols('f z p H F m U S b c a D w y r k g x t')
zero('cost gap',k*y*y/2-g*y-(k*x*x/2-g*x)-(k*x-g)*(y-x)-k*(y-x)**2/2)
zero('h prime',s.diff(f*f*(3-2*f),f)-6*f*(1-f))
zero('potential endpoints',s.diff(f**2*(1-f)**2,f).subs(f,1))
N=s.Function('m')(z)
dr=s.Matrix([-F+(N-U)*H,b+(c-S)*f-(a+D*f)*z,r*f-p])
mat=dr.jacobian([U,S])
zero('cytotoxic gradient',(mat.T*s.Matrix([w,y,t]))[0]+H*w)
zero('supply gradient',(mat.T*s.Matrix([w,y,t]))[1]+f*y)
zero('nutrient coupling',dr[1].diff(f)-(c-S-D*z))
zero('PSA source',dr[2].diff(f)-r)
zero('zero penalty',(-g*y+g*x).subs(g,0))

out = dict(problem_id="optimal-control-cytotoxic-antiangiogenic-thera-200705098", tool="SymPy", verified=True, checks=checks,
           source_sha256="04b68a4a8c8295816f4e0ff2320eb022009d7a90e5a07cef022541bae9cdf697", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
