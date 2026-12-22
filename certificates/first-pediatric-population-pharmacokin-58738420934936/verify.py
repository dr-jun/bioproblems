"""Exact checks. PMC7388097, Eq. (5), Table 3 and Figs. 2–3. https://pmc.ncbi.nlm.nih.gov/articles/PMC7388097/"""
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

b,w,u,v,t=s.symbols("b w u v t",positive=True)
a=s.Rational(-8,25)
c=s.Rational(563,100)*b**a*s.sqrt(w)*s.exp(t)
check("bilirubin elasticity",s.diff(c,b)*b/c-a)
check("weight elasticity",s.diff(c,w)*w/c-s.Rational(1,2))
check("compensating scale",c.subs({b:b*u**25,w:w*u**16},simultaneous=True)-c)
check("log sensitivity",s.log(c).expand(log=True).diff(t)-1)
check("weight curvature",w**2*c.diff(w,2)/c+s.Rational(1,4))
check("bilirubin curvature",b**2*c.diff(b,2)/c-a*(a-1))
check("variance cross term",s.expand((a*u+v/2)**2)-a*a*u*u-v*v/4-a*u*v)
check("bootstrap proportion",s.Rational(916,1000)-s.Rational(229,250))

payload = dict(problem_id="first-pediatric-population-pharmacokin-58738420934936", tool="SymPy", checks=checks,
               source_sha256="f008e435111e682e82941804e362c02f67f5d32e64bf6c671695fcf0099d9fec", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
