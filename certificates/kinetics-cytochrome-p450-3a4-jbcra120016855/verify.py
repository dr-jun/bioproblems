"""Exact checks. PMC7948456, Fig. 4, Table 1 footnote, Fig. 10 kinetic model. https://pmc.ncbi.nlm.nih.gov/articles/PMC7948456/"""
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

A,k,v,h,t,q=s.symbols('A k v h t q',positive=True)
Y=lambda n:A*(1-q**n)+n*h*v
d=[s.expand(Y(i+1)-Y(i)) for i in range(3)]
check("recover ratio",s.cancel((d[1]-d[2])/(d[0]-d[1]))-q)
check("recover amplitude",(d[0]-d[1])/(1-q)**2-A)
check("recover terminal slope",(d[1]-q*d[0])/(h*(1-q))-v)
check("linear degeneracy",(d[0]-d[1]).subs(q,1))
curve=A*(1-s.exp(-k*t))+v*t
check("initial rate",s.diff(curve,t).subs(t,0)-A*k-v)
check("terminal rate",s.limit(s.diff(curve,t),t,s.oo)-v)
check("half-time",s.diff(curve,t).subs(t,s.log(2)/k)-v-A*k/2)
check("Prism scale",A*(1-s.exp(-k*t)+v*t)-curve-(A-1)*v*t)
check("reparameterized",A*(1-s.exp(-k*t)+v/A*t)-curve)

payload = dict(problem_id="kinetics-cytochrome-p450-3a4-jbcra120016855", tool="SymPy", checks=checks,
               source_sha256="aee846c80fedd95fc56fe1d17e50ab573937e6973435c869ff6af6b4d0391ebe", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
