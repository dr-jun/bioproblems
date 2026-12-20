"""Eqs. (1)–(6), Criteria for model assessment (8)–(15) and discussion. https://pmc-oa-opendata.s3.amazonaws.com/PMC5339962.1/PMC5339962.1.xml"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

K,v,r,b,w,t,l,z=s.symbols('K v r b w t l z', positive=True)
a=(K/v-1)*s.exp(r*w)
V=K/(1+a*s.exp(-r*t))
check("logistic shifted identity",s.simplify(V-K*v*s.exp(r*(t-w))/(K+v*(s.exp(r*(t-w))-1)))==0)
check("initial value",s.simplify(V.subs(t,w)-v)==0)
L=s.log(v)+r/b*(1-s.exp(-b*(t-w)))
check("Gompertz invariants",s.simplify(L-(s.log(v)+r/b-r/b*s.exp(b*w)*s.exp(-b*t)))==0)
check("Gompertz rate observable",s.simplify(L.diff(t,2)+b*L.diff(t))==0)
check("KJMA at lambda=1",s.simplify(s.limit(1-(1+l*z)**(-1/l),l,0)-1+s.exp(-z))==0)
check("modified exponent differs at finite shape",1-(1+2)**(-s.Integer(1)) != 1-s.exp(-2))
check("delay sensitivity null direction",s.simplify(V.diff(w)+V.diff(v)*r*v*(1-v/K))==0)

result=dict(problem_id="is-cancer-pure-growth-s128850173159y",tool="SymPy",verified=True,checks=checks,source_sha256="e3b5e0f960a18200aad5b17ffc41929ae6b770f8bea35ea3cf12e284715a692d")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
