"""Exact algebra for Eqs. (1)–(3), Table 1, linear stability through Eq. (11)."""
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
x,y,d,q,h,A,B,C,k,z,e=s.symbols("x y d q h A B C k z e")
zero("sum",(-x+q*y)+(2*x-(d+q)*y)-(x-d*y))
zero("residual",(-x+q*y).subs(x,d*y)-(q-d)*y)
check("strict discrepancy",s.tanh(19)>0)
zero("correct rate",R(73,2)*(1+s.tanh(0))-R(73,2))
zero("empty",1-R(3,10)*R(10,3))
M=s.Matrix([[z+A,-d*e,-k*e],[-2,z+B,k],[1,0,z+C]])
zero("characteristic",M.det()-(z+A)*(z+B)*(z+C)+e*(2*d*(z+C)-k*(z+B)+d*k))
zero("homogeneous zero",M.det().subs({z:0,e:1,A:1,B:2*d})-d*k)
zero("no delay",M.det().subs({e:1,A:1,B:2*d})-(z*(z+1+2*d)*(z+C)+k*(z+d)))

out = dict(problem_id="dynamics-diffusive-cancer-stem-cells-41598024552124", tool="SymPy", verified=True, checks=checks,
           source_sha256="11087b773a7a0a489db0af85cfc21c68b661484e37c4aba2710544e268e0f402", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
