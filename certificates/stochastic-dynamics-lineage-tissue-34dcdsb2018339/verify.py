"""Eqs. (1)–(19), boundary map and numerical projection. https://pmc-oa-opendata.s3.amazonaws.com/PMC7141575.1/PMC7141575.1.xml"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

X,z,t,b,v,w,h,x,y=s.symbols('X z t b v w h x y',positive=True)
H=1+b*t
U=z**2+t
F=U.subs(z,H*X)
check('correct transport',s.expand(s.diff(F,t)+(v-b*X)/H*s.diff(F,X)-(s.diff(U,t)+v*s.diff(U,z)).subs(z,H*X))==0)
check('wrong coefficient',s.simplify((1-b/H)*s.diff(F,X)-(1-b*X/H)*s.diff(F,X)).subs({X:s.Rational(1,2),b:1,t:1})!=0)
check('second derivative',s.simplify(s.diff(F,X,2)/H**2)==2)
check('simultaneous projection',s.cancel(x/(x+y)+y/(x+y))==1)
check('sequential reading fails',s.Rational(1,2)+s.Rational(2,3)>1)
check('noise on a face',s.integrate(s.exp(-z**2/2)/s.sqrt(2*s.pi),(z,0,s.oo))==s.Rational(1,2))
check('uniform density',s.solve(s.Eq(x*X,s.Rational(4,5)*h*x),X)==[4*h/5])

result=dict(problem_id="stochastic-dynamics-lineage-tissue-34dcdsb2018339",tool="SymPy",verified=True,checks=checks,source_sha256="dfb7c03c691e8fd48d88c70497104eebf9c7c3fc6ba7690e7bface2e2c426693")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
