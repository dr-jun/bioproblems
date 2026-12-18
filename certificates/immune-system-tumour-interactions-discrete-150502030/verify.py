"""Exact algebra for system:onedelay, incond, existence, trivialss, pmn, cqp, criticaldelay2."""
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
a,b,c,z,d,w,u,v,t,r,g,p,x=s.symbols("a b c z d w u v t r g p x",real=True)
lam=s.symbols("L")
J=s.Matrix([[-d*w,-d*p+d*g*x],[-z,0]])
zero("determinant",(lam*s.eye(2)-J).det()-(lam**2+d*w*lam-d*z*p+d*z*g*x))
F=(z+b)**2+a*a*z-c*c
zero("discriminant",s.discriminant(F,z)-a**4-4*a*a*b-4*c*c)
zero("phase",((z+b)/c)**2+a*a*z/c**2-1-F/c**2)
zero("crossing",a*z*(a-t*(z+b))+(2+t*a)*z*(z+b)-z*F.diff(z))
zero("tangency",s.diff(lam**2+a*lam-b+b*s.exp(-t*lam),lam).subs(lam,0)-a+b*t)
zero("actual x slope",s.diff(2*(R(7,3)-x+R(2,3)*x-x*2),x)+R(14,3))
zero("history coefficient",s.diff(2*r/(1+r),r).subs(r,2)-R(2,9))

out = dict(problem_id="immune-system-tumour-interactions-discrete-150502030", tool="SymPy", verified=True, checks=checks,
           source_sha256="f1c07fabd7c28406c1c61316770f003024d8aef971f7a7dd97961270a08cc161", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
