"""Exact algebra for Eqs. (5)–(7), (25)–(27), Theorems 2, 8 and 9."""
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
x,y,z,w,l,h=s.symbols('x y z w l h')
F=1+x*y/(1+y)-3*x*y-x
G=y*(1-y-x)
zero('boundary',((F+3*G/2)*(1+y)).subs(x,1-3*y/2)-y*(21*y*y+9*y-2)/4)
zero('boundary growth',G.subs(x,1-3*y/2)-y*y/2)
zero('equilibrium X',35+14-2*7-5*7)
zero('equilibrium Y',8*(1-R(1,8))-7)
zero('delay determinant',s.det(s.Matrix([[l+3+2*h,-7+14*h],[1,l+1]]))-(l*l+4*l+10+(2*l-12)*h))
r=4+2*s.sqrt(15)
zero('frequency',(r-10)**2+16*r-144-4*r)
check('interval',11<r and r<12)
check('negative phase',2*(r-10)-48<0)
check('nonzero cosine',-12*(r-10)-8*r<0)
B,C,D,E=s.symbols('B C D E')
zero('phase norm',(E*(w*w-C)-D*B*w*w)**2+w*w*(D*(w*w-C)+B*E)**2-(E**2+D**2*w*w)*((w*w-C)**2+B*B*w*w))

out = dict(problem_id="dynamical-behaviors-class-immunogenic-tumor-15520171642976", tool="SymPy", verified=True, checks=checks,
           source_sha256="689258fa5249573ba8976fa210140244e9c693d903fb20b3a3114c55ad3464c0", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
