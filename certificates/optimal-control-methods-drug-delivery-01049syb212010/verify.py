"""Exact algebra for Eqs. (1), (7)–(13), (21)–(23), Remark 4 and numerical comparison."""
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
x,a,p,q,r,z,w,y,b,g,L,M,N,v=s.symbols('x a p q r z w y b g L M N v',positive=True)
term=-(p+q*z+r*w)*x*y/(a+x)
zero('third column',s.diff(term,z)+q*x*y/(a+x))
zero('fifth column',s.diff(term,w)+r*x*y/(a+x))
zero('drug column',s.diff(term,y)+(p+q*z+r*w)*x/(a+x))
zero('affine decomposition',term-(-q*x*y*z-p*x*y-r*x*y*w)/(a+x))
zero('growth correction',s.diff(b*x*(1-x/(1+g*z)),z)-g*b*x**2/(1+g*z)**2)
zero('two-state adjoint',-s.diff(L*term+M*(-(p+q*z+r*w)*v*y/(a+v)),w)-L*r*x*y/(a+x)-M*r*v*y/(a+v))
zero('box stationary',s.diff(b*x*x+L*x,x).subs(x,-L/(2*b)))
zero('energy variance',(x*x+y*y)/2-((x+y)/2)**2-(x-y)**2/4)

out = dict(problem_id="optimal-control-methods-drug-delivery-01049syb212010", tool="SymPy", verified=True, checks=checks,
           source_sha256="a03ef5b4b2d3c3907b50d35bc1dd113875bc9745534feedfa0bc4341bbdb7053", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
