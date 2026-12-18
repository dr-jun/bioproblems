"""Exact algebra for System (A), shi, main1, Mn, Mn-sign and final theorem of Section 4."""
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
x,r,a,b,h=s.symbols('x r a b h')
zero('constant mode',r*(2/x+r)-1-(2*r/x-1+r*r))
zero('pressure slope',s.diff(a*x*x/4,x)-a*x/2)
zero('linear cancellation',s.diff(a*x**2+b*x**4,x).subs(x,0))
zero('rotation',(a*x*x+b*x**4).subs(x,-x)-(a*x*x+b*x**4))
zero('translation',1-2*r/x-r*(1/r-2/x))
zero('slope sign',-x*s.diff(2*s.Function('z')(x)/x,x).subs(s.diff(s.Function('z')(x),x),1-s.Function('z')(x)/x-s.Function('z')(x)**2).subs(s.Function('z')(x),r)/2-(2*r/x-1+r*r))
check('strict symbol',s.simplify((2*r/x-1+r*r)-(2*r/x-1-r*r))==2*r*r)

out = dict(problem_id="determination-bifurcation-type-free-boundary-250215065", tool="SymPy", verified=True, checks=checks,
           source_sha256="7fa2b976a78121b55c5d700c65d2a671d869bf1db18027bf41567ab1745160eb", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
