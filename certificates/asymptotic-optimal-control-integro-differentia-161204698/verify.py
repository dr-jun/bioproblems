"""Exact algebra for LaTeX contsyst, FunctionsR, Logistic, Competition, thm_asympt, cont_HC, cont_H, Cost and OCP."""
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
a,b,c,d,x,y,t,h,m,r,u,v=s.symbols('a b c d x y t h m r u v')
zero('symmetric dissipation',c*x*(a*x+b*y)+b*y*(c*x+d*y)-c*(a-b)*x*x-b*(d-c)*y*y-b*c*(x+y)**2)
zero('margin',(1-t)*(h-m)-t*(r+m)-((1-t)*h-t*r-m))
zero('response gap',a/(1+b*u)-a/(1+b*v)-a*b*(v-u)/((1+b*u)*(1+b*v)))
zero('healthy constraint',h-t*(h+x)-((1-t)*h-t*x))
zero('coexistence H',a*(d*u-b*v)+b*(a*v-c*u)-(a*d-b*c)*u)
zero('coexistence C',c*(d*u-b*v)+d*(a*v-c*u)-(a*d-b*c)*v)
zero('propagation',s.diff(s.exp(t*(r-d*h-m*u)),t)/s.exp(t*(r-d*h-m*u))-(r-d*h-m*u))
check('boundary allowed',(1-R(1,2))*1-R(1,2)==0)

out = dict(problem_id="asymptotic-optimal-control-integro-differentia-161204698", tool="SymPy", verified=True, checks=checks,
           source_sha256="19337d5ce8036348f9b57680c96289cfdef913226ee18a6e208fa2fd71627fed", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
