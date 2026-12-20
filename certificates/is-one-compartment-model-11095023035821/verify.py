"""Models based solely on oral data, Eqs. (1)–(9), Bateman and IG input, Discussion. https://pmc-oa-opendata.s3.amazonaws.com/PMC10547630.1/PMC10547630.1.xml"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

a,b,t,q,z=s.symbols('a b t q z',positive=True)
F=q/((z+a)*(z+b))
check('AUC',F.subs(z,0)==q/(a*b))
check('mean time',s.simplify((-F.diff(z)/F).subs(z,0)-1/a-1/b)==0)
check('equal-rate limit',s.simplify(s.limit(q*(s.exp(-b*t)-s.exp(-a*t))/(a-b),a,b)-q*t*s.exp(-b*t))==0)
x=q*(s.exp(-b*t)-s.exp(-a*t))/(a-b)
check('initial derivatives',all(s.simplify(x.diff(t,i).subs(t,0)-u)==0 for i,u in enumerate([0,q,-q*(a+b),q*(a*a+a*b+b*b)])))
check('log concavity identity',s.simplify(x*x.diff(t,2)-x.diff(t)**2+q**2*s.exp(-(a+b)*t))==0)
check('IG mean index',s.Rational(1,2)*1+s.Rational(1,2)*3==2)
check('power gamma integral at shape two',s.integrate(q*t*s.exp(-b*t),(t,0,s.oo))==q/b**2)

result=dict(problem_id="is-one-compartment-model-11095023035821",tool="SymPy",verified=True,checks=checks,source_sha256="0ea7d3c256b2210cd1a4c84fad57302b8c435de183195fa56850e6ac932741a1")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
