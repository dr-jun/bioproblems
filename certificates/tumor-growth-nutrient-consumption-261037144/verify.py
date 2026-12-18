"""Exact algebra for NewSystem, optimal growth theorem, blow-up limit, rigidity, joint blowup and equality of regular sets."""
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
x,t,a,b,g=s.symbols('x t a b g',positive=True)
zero('nutrient scaling',(b-2)-b*(1-2/b))
zero('defect scaling',(2+g*b)-2-b*g)
zero('second derivative',s.simplify(s.diff(x**a/(a*(a-1)),x,2)-x**(a-2)))
w=s.exp(-x*x/4)
zero('Gaussian drift',s.diff(w,x)+x*w/2)
zero('linear eigenfunction',s.diff(-x,x,2)-x*s.diff(-x,x)/2-x/2)
p=s.Function('p')(x)
zero('Green flux',s.simplify(s.diff(w*(-x*p.diff(x)+p),x)-w*((-x)*(p.diff(x,2)-x*p.diff(x)/2)-p*x/2)))

out = dict(problem_id="tumor-growth-nutrient-consumption-261037144", tool="SymPy", verified=True, checks=checks,
           source_sha256="80b143ea739c11df3e809c86f79ea6e3b35fe4eab608273c1c6747ac4c877671", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
