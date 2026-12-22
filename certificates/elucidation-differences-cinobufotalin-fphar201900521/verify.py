"""Exact checks. PMC6533572, Eq. (3), Eqs. (4)–(6), Tables 4–5. https://pmc.ncbi.nlm.nih.gov/articles/PMC6533572/"""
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

a,b,x,y,t,r,h=s.symbols("a b x y t r h",positive=True)
c=[a*x**i+b*y**i for i in range(4)]
d=c[0]*c[2]-c[1]**2
check("Hankel determinant",d-a*b*(x-y)**2)
check("sum of poles",c[0]*c[3]-c[1]*c[2]-d*(x+y))
check("product of poles",c[1]*c[3]-c[2]**2-d*x*y)
check("weight",c[1]-y*c[0]-a*(x-y))
check("recurrence",c[3]-(x+y)*c[2]+x*y*c[1])
K=(a*y+b*x)/(a+b)
check("elimination",x*y/K-(a+b)/(a/x+b/y))
check("transfer",x+y-K-x*y/K-a*b*(x-y)**2/((a+b)**2*K))
check("flux ratio",s.Rational(424*338,194*359)-s.Rational(71656,34823))
check("control contrast",int(424*338<=2*194*359 or 345*234>=2*321*248))
check("zero determinant identity",d.subs(x,y))

payload = dict(problem_id="elucidation-differences-cinobufotalin-fphar201900521", tool="SymPy", checks=checks,
               source_sha256="3a9d9146b2cb9da1ebbf4d3f2e49e50077f32b88957349fe1168d5c00897e134", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
