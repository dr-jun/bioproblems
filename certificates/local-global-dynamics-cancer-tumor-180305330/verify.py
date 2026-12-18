"""Exact algebra for Eqs. (1.3), (1.8)–(1.11), Remark 3.1, Theorems 4.1–4.2."""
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
x,y,z,u,l,t=s.symbols('x y z u l t')
g=2*(1-s.exp(-u))
v=s.log(4)
F=s.Matrix([x*(1-x-y-z-g),y*(1-x-y-g),z*(x/(x+1)-x-1-g),v-u])
a={x:0,y:0,z:0,u:v}
for i,j in enumerate(F.subs(a)):
    zero('rest '+str(i),j)
zero('spectrum',F.jacobian([x,y,z,u]).subs(a).charpoly(l).as_expr()-(l+R(1,2))**2*(l+R(5,2))*(l+1))
zero('PK law',s.diff(s.exp(-t),t)+s.exp(-t))
zero('dose term',g.subs(u,v)-R(3,2))
check('axes infeasible',1-g.subs(u,v)<0)

out = dict(problem_id="local-global-dynamics-cancer-tumor-180305330", tool="SymPy", verified=True, checks=checks,
           source_sha256="4443298cc2acede4083627a0fe4fa77d6e544fc91bdc71ebaa6d6d1e62bb8321", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
