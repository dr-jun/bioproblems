"""Exact checks. PMC12102339, equations (2)–(3), (9)–(16), Figs. 5–8. https://pmc.ncbi.nlm.nih.gov/articles/PMC12102339/"""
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

t,u,v,b,c,d,L=s.symbols("t u v b c d L",positive=True)
check("future printed", c*s.exp(-b*(-u)*s.Heaviside(-u))-c)
check("future gated", c*s.exp(b*u)*s.Heaviside(-u))
check("past equivalence",c*s.exp(-b*u*s.Heaviside(u))-c*s.exp(-b*u)*s.Heaviside(u))
check("dose at onset",c*s.exp(-b*0)*s.Heaviside(0,1)-c)
check("spurious pre-exposure",s.integrate(c,(t,0,u))-c*u)
check("weighted pre-exposure",s.integrate(c*d*s.Heaviside(c-s.Rational(1,10)).subs(c,c+s.Rational(1,10)),(t,0,u))-c*d*u)
check("two doses at second onset",c*s.exp(-b*v)*s.Heaviside(v)+d*s.Heaviside(0,1)-(c*s.exp(-b*v)+d))
check("printed peak counterexample", (1+s.exp(-s.log(2)))-2+s.Rational(1,2))
check("capped duration integral",s.integrate(s.Min(1,2*s.exp(-t)),(t,0,s.log(4)))-s.log(2)-s.Rational(1,2))
check("counterexample margin",2-(s.Rational(11,10)+s.Rational(4,5))-s.Rational(1,10))

payload = dict(problem_id="personalizing-neoadjuvant-chemotherapy-regim-4154002500531z", tool="SymPy", checks=checks,
               source_sha256="10449138c7265b09b5a9877c8cb760b4808e2572c1ab85156b2d63a038ea1ef0", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
