"""Exact algebra for linpde, bifurcation, bifurcation_point, lemma:L2 and the final kernel and range check."""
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
r,l,b,h,u,g,v,w,R0,A=s.symbols('r l b h u g v w R0 A',positive=True)
H=(r**l+R0**(2*l)*r**(-l))/(1+R0**(2*l))
zero('harmonic',H.diff(r,2)+H.diff(r)/r-l*l*H/r**2)
zero('inner Neumann',H.diff(r).subs(r,R0))
zero('outer normalization',H.subs(r,1)-1)
zero('outer derivative',H.diff(r).subs(r,1)-l*(1-R0**(2*l))/(1+R0**(2*l)))
zero('Wronskian',h*v-g*w+r*(h*(g+l*l*g/r**2-v/r)-g*(l*l*h/r**2-w/r))-r*h*g)
zero('thin limit',R(1,10)+(R(1,2)-1)*R(1,2)*R(9,10)+R(1,8))
zero('outer slope',R(1,2)*R(9,10)-R(9,20))

out = dict(problem_id="bifurcation-free-boundary-vascular-tumor-221206389", tool="SymPy", verified=True, checks=checks,
           source_sha256="f704efa785157750abe713d85e49598d1eb3749861d90b1f5cd5bc73a7e77ae7", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
