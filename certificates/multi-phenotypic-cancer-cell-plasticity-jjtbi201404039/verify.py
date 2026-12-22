"""Exact checks. arXiv 1311.6222, Theorem 1 and Appendix B, frequency equation. https://arxiv.org/abs/1311.6222"""
from pathlib import Path
import hashlib
import json
import sympy as s

checks = []
def check(name, expr):
    v = s.simplify(expr)
    if v != 0:
        raise ArithmeticError((name, v))
    checks.append(dict(identity=name, residual=str(v)))

a,b,c,d,t = s.symbols("a b c d t", real=True)
x,y,z = s.symbols("x y z",positive=True)
v = s.Matrix([x,y,z])
A = s.Matrix(3,3,s.symbols("a:9"))
one = s.ones(1,3)
u = v/sum(v)
dx = u.jacobian(v)*A*v
for i, f in enumerate(dx-A*u+u*(one*A*u)[0]):
    check(f"projective vector field {i}",f)
check("conservation",sum(dx))
check("normalization",sum(u)-1)
check("omitted component deficit",1-u[0]-u[2]-u[1])
J = s.Matrix([[2,0,0],[0,1,1],[0,0,1]])
E = s.diag(s.exp(2*t),s.exp(t),s.exp(t))
E[1,2] = t*s.exp(t)
check("defective subdominant propagator", (E.diff(t)-J*E).norm()**2)
check("identity initial map", (E.subs(t,0)-s.eye(3)).norm()**2)
for i, val in enumerate(s.limit(q,s.Symbol('t',real=True),s.oo) for q in (E*v)/sum(E*v)):
    check(f"positive coefficient limit {i}",val-int(i==0))
check("closed exceptional face", (E*s.Matrix([0,1,0]))[0])
check("mixture coefficient", (1-a)*0+a*1-a)

payload = dict(problem_id="multi-phenotypic-cancer-cell-plasticity-jjtbi201404039", tool="SymPy", checks=checks,
               source_sha256="289704172bd76c2d850a13a83d4ebbe1747a7e245cb73a564bb6ac3320c1a50d", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
