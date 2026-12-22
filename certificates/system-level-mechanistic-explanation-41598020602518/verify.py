"""Exact checks. PMC7044435, Methods, Boolean and continuous networks, SHR movement equations and Fig. 3. https://pmc.ncbi.nlm.nih.gov/articles/PMC7044435/"""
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

q,u,d,x,y,w,p=s.symbols("q u d x y w p",positive=True)
G=(q-u)/((q-1)*(1+q*u))
G0,G1=G.subs(u,1),G.subs(u,1/q**2)
check("off baseline",G0-1/(q+1))
check("on exceeds one",G1-1-1/(q*(q+1)))
check("gate derivative",-s.diff(G,u)-(1+q**2)/((q-1)*(1+q*u)**2))
H=s.cancel((G-G0)/(G1-G0))
check("normalized off",H.subs(u,1))
check("normalized on",H.subs(u,q**-2)-1)
check("symmetric half",H.subs(u,1/q)-s.Rational(1,2))
check("two-state exchange",x+d*y-d*x/2+y+d*x/2-d*y-x-y)
check("steady ratio", (d*y-d*x/2).subs(x,2*y))
check("four outgoing edges",x-4*d*x+sum(d*x for _ in range(4))-x)
check("overshoot",G1.subs(q,2)-s.Rational(7,6))

payload = dict(problem_id="system-level-mechanistic-explanation-41598020602518", tool="SymPy", checks=checks,
               source_sha256="b39fba01d06c13ba1e2d33081b564567af2fed4520cbc55c70b2aed12ab3c9f9", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
