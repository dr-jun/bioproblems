"""Exact algebra for Eqs. (1)–(18), payoff and parameter tables, Figs. 5–6."""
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
x=s.Matrix([R(1,2),R(1,4),R(1,4)])
A=s.Matrix([[3,R(3,2),R(3,2)],[4,2,R(14,5)],[R(37,10),1,R(11,5)]])
f=s.ones(3,1)+(A*x-s.ones(3,1))/5
for i,v in enumerate([R(5,4),R(36,25),R(133,100)]):
    zero('fitness '+str(i),f[i]-v)
v=s.diag(*x)*(f-s.ones(3,1)*f.dot(x))
zero('tangent simplex',sum(v))
zero('strict outward',v[1]+v[2]-R(27,800))
zero('at cap',x[1]+x[2]-R(1,2))
check('Fig 5 invalid simplex',R('0.4')+R('0.05')+R('0.01')!=1)
check('PK boundary',R('1.5')*R('0.7')/R('1.2')==R(7,8))

out = dict(problem_id="optimal-adaptive-cancer-therapy-evolutionary-nalpone0320677", tool="SymPy", verified=True, checks=checks,
           source_sha256="87902e75b9824058d8b70b2a1b258b92803ce31edd789b3432246d2b5c2e5d87", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
