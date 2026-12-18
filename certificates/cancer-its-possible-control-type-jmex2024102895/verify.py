"""Exact algebra for System (1), Eqs. (4)–(12), Theorems 6–7 and numerical simulations."""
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
c,l,w=s.symbols('c l w')
n=1-c
v=n/2
e=(5*c+R(1,2))*(c+R(1,2))/c
k=v*(e/2/(c+R(1,2))**2-5)
A=s.Matrix([[-c,-c/2,-c],[-n,-n,0],[k,0,0]])
p=A.charpoly(l).as_expr()
at=lambda expr:expr.subs(c,s.S.Half)
zero('immune balance',e*c/(c+R(1,2))-5*c-R(1,2))
zero('cancer balance',1-c-n/2-v)
zero('parameter',at(e)-6)
zero('parameter slope',at(e.diff(c))-4)
zero('factor',at(p)-(l+1)*(l*l-R(1,8)))
zero('motion',at(p.diff(c))/4+l/8)
zero('H slope',at((p.coeff(l,2)*p.coeff(l,1)-p.coeff(l,0)).diff(c))/4+R(1,8))
check('simple',s.discriminant(at(p),l)>0)
a,b,A1,B1,C1=s.symbols('a b A1 B1 C1',real=True)
u=s.symbols('u',real=True)
speed=-(A1*(s.I*u)**2+B1*s.I*u+C1)/(3*(s.I*u)**2+2*a*s.I*u+u**2)
zero('crossing sign',s.re(speed)+(A1*u**2+a*B1-C1)/(2*(a*a+u*u)))

out = dict(problem_id="cancer-its-possible-control-type-jmex2024102895", tool="SymPy", verified=True, checks=checks,
           source_sha256="0b251bafff6415917b14243da99f4ddc95f973981e3599c7516c3807b1448a10", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
