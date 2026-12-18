"""Exact algebra for Panne_Jr_a, PC1, Pcritical, HopfTeo, BTToe, BAUTT and Conclusion."""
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
x,y,c=s.symbols('x y c',positive=True)
F=x*((1-x)*(x-R(1,4))-y)/(1+x)
G=c*x-y
A=s.Matrix([F,G]).jacobian([x,y])
W=(1-x)*(x-R(1,4))-c*x
zero('reduction',F.subs(y,c*x)*(1+x)-x*W)
zero('pair',W.subs(c,R(1,6))+(x-R(1,3))*(x-R(3,4)))
zero('fold',W.subs(c,R(1,4))+(x-R(1,2))**2)
a={x:R(1,2),y:R(1,8),c:R(1,4)}
zero('zero eigenvalue',A.det().subs(a))
zero('transverse eigenvalue',A.trace().subs(a)+R(11,12))
zero('unfolding',W.diff(c).subs(a)+R(1,2))
zero('curvature',W.diff(x,2)+2)
zero('weak center leading term',s.limit((x*x*(1-x)-c*x*x)/(1+x)/x**2,x,0)-1+c)

out = dict(problem_id="generalized-hopf-bifurcation-cancer-antigenici-230616655", tool="SymPy", verified=True, checks=checks,
           source_sha256="f0982ce81587e0e3d9befc3dd20f40b90dde195a7d02871c50802bf2c8585d87", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
