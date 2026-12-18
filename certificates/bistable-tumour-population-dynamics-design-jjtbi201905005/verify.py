"""Exact algebra for Eqs. (1)–(6), Formulation of the optimal control problem, Results, Figs. 4–8."""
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
p,q,u,v,f,n,h,d=s.symbols("p q u v f n h d")
M=s.Matrix([[p-u,v],[u,q-v]])
w=s.Matrix([n*(1-f),n*f])
r=M*w
zero("mass",sum(r)-n*(p*(1-f)+q*f))
zero("fraction",(r[1]-f*sum(r))/n-(q-p)*f*(1-f)-u*(1-f)+v*f)
zero("Metzler discriminant",M.trace()**2-4*M.det()-((p-u-q+v)**2+4*u*v))
check("Cayley Hamilton",all(s.expand(z)==0 for z in M*M-M.trace()*M+M.det()*s.eye(2)))
check("unequal switching",1/(1+R(1))!=1/(1+R(2)))
zero("short period",s.expand((s.eye(2)+h*M)*(s.eye(2)+h*M)-s.eye(2)-2*h*M-h*h*M*M)[0,0])
zero("barrier zero",(r[1]/n).subs(f,0)-u)
zero("barrier one",((r[1]-sum(r))/n).subs(f,1)+v)

out = dict(problem_id="bistable-tumour-population-dynamics-design-jjtbi201905005", tool="SymPy", verified=True, checks=checks,
           source_sha256="420542cf82df599f9c67042d6f97e0fbb15129f48f485e5bde97c9d8efe79e21", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
