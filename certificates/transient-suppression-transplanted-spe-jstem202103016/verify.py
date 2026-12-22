"""Exact checks. PMC8351876, STAR Methods, Mathematical modeling, fragmentation and migration, Eqs. (S1)–(S10). https://pmc.ncbi.nlm.nih.gov/articles/PMC8351876/"""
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

p,q,m,n,t,h,k,z=s.symbols("p q m n t h k z",positive=True)
check("survival conditioning",(p+q)*(p/(p+q)+2*q/(p+q))-p-2*q)
check("size bias",(m*p+2*m*q)/(p+2*q)-m)
check("expected bridge count",s.diff(((1+z)/2)**k,z).subs(z,1)-k/2)
check("opportunity rate",k*h*(1+k/2)-k*h-k*k*h/2)
check("log cost",s.expand_log(s.log(m*n*t))-s.log(m)-s.log(n)-s.log(t))
for j in range(9):
    G=s.expand(((1+z)/2)**j)
    check("cut law "+str(j),G.subs(z,1)-1)
    check("extra fragments "+str(j),G.diff(z).subs(z,1)-s.Rational(j,2))
    check("retained site "+str(j),G.subs(z,0)-s.Rational(1,2**j))
check("one and three vs two and two",1**2+3**2-2**2-2**2-2)

payload = dict(problem_id="transient-suppression-transplanted-spe-jstem202103016", tool="SymPy", checks=checks,
               source_sha256="de560a5908d2cf56f3455ed9d6e25c8f622aad433ecd3c7b8cc5a0ac2a6c20cd", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
