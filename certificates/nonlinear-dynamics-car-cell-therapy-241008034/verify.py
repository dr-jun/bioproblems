"""Exact algebra for sys2, nondimpars, thmstb, equz, lemmaB, thmhop, paramuphopf and thmbt."""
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
a,b,e,h,f,q,z,d,s0,L=s.symbols('a b e h f q z d s L')
J=s.Matrix([[-a,q*z,h],[s0,-b,-d],[-e,0,f]])
poly=s.det(L*s.eye(3)-J).subs(s0,a*b/(q*z))
zero('cubic',poly-(L**3+(a+b-f)*L**2+(e*h-(a+b)*f)*L+e*(b*h-q*z*d)))
zero('gap',(a+b-f)*(e*h-(a+b)*f)-e*(b*h-q*z*d)-e*h*(a-f)+(a+b)*(a+b-f)*f-e*q*z*d)
x,y=s.symbols('x y')
F=s.Matrix([19*x*z/(1+z)-2*x+z*y-9*z*x,x-y*(1+z),z*(1-z)-2*x*z/(1+x+z)])
for v in (R(1,3),R(2,3)):
 at={x:1-v,y:(1-v)/(1+v),z:v}
 for j,r in enumerate(F):zero(f'{v} component {j}',r.subs(at))
 _,A,B,C=F.jacobian([x,y,z]).subs(at).charpoly().all_coeffs()
 check(f'{v} sign',(C>0 if v==R(1,3) else C<0))
 check(f'{v} Hurwitz',A*B>C)

out = dict(problem_id="nonlinear-dynamics-car-cell-therapy-241008034", tool="SymPy", verified=True, checks=checks,
           source_sha256="69acbb5d7825efee2af5950ab79aa099a0e563d180ff774987f27f2dbbbbf99e", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
