"""Exact algebra for model, ini, thm1–thm3, P_h-matrix, ec_differentiate and group1r."""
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
u,b,h,e,a,d,x,y,z,w=s.symbols('u b h e a d x y z w')
Q=s.Matrix([[u,a/2,d/2],[a/2,b,(b*h-e)/2],[d/2,(b*h-e)/2,e]])
X=s.Matrix([x,y,z])
zero('quadratic',(X.T*Q*X)[0]-u*x*x-b*y*y-e*z*z-a*x*y-d*x*z-(b*h-e)*y*z)
zero('completion',16*u*Q.det()-(4*u*b-a*a)*(4*u*b*(1+h)-(a+d)**2)+(2*u*(e-b*h-2*b)+a*(a+d))**2)
zero('vertex',Q.det().diff(e).subs(e,b*h+2*b-a*(a+d)/(2*u)))
zero('boundary gain',x*x+(u-1)*x-u*x*x-(u-1)*x*(1-x))
zero('endpoint polynomial',(1-w*w)*x*x-2*x+1-((1-w)*x-1)*((1+w)*x-1))
zero('monotone sides',s.diff((a+b*x)**2/(4*x),x)-(b*x-a)*(b*x+a)/(4*x*x))
zero('healthy reduction',b*h-(a*b)*(h/a))

out = dict(problem_id="global-stability-pde-ode-acid-230204765", tool="SymPy", verified=True, checks=checks,
           source_sha256="92b921f5b50655302cbcaca78a56d994d6cc91d1446308c6129d707e3113aef4", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
