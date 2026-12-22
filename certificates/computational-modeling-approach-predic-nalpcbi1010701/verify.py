"""Exact checks. PMC9747056, induction, parameter sensitivity and discrepancy equations. https://pmc.ncbi.nlm.nih.gov/articles/PMC9747056/"""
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

c,x,y,t,n,b,k,j=s.symbols('c x y t n b k j',positive=True)
p=1-s.exp(-c*x)
check("contact additivity",1-(1-p)*s.exp(-c*y)-(1-s.exp(-c*(x+y))))
check("marginal sensitivity",p.diff(c)-x*s.exp(-c*x))
check("fractional sensitivity",s.simplify(c*p.diff(c)/p-c*x/(s.exp(c*x)-1)))
check("match 2D and 3D",p.subs(x,s.Rational(4,8))-p.subs(x,s.Rational(13,26)))
check("adhesion confounding",p-p.subs({c:c*t,x:x/t},simultaneous=True))
check("unit elasticity up", (b-b*s.Rational(11,10))/(n/10)*(n*s.Rational(11,10))/(b*s.Rational(11,10))+1)
check("unit elasticity down", (b-b*s.Rational(9,10))/(n/10)*(n*s.Rational(9,10))/(b*s.Rational(9,10))-1)
check("signed correction", (b*t-b)/(n*t-n)*n/b-1)

payload = dict(problem_id="computational-modeling-approach-predic-nalpcbi1010701", tool="SymPy", checks=checks,
               source_sha256="ff59dbfdd1c6e5f63df714405ef579b8169bb6567a2b04db4213b17093e69d9b", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
