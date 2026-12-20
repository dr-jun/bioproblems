"""Eqs. (1)–(16), optimal control section after Fig. 4, integral with fourth power and 28-day horizon. https://pmc-oa-opendata.s3.amazonaws.com/PMC10101497.1/PMC10101497.1.xml"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

x,t,r=s.symbols('x t r',positive=True)
check('equal total',s.integrate(x,(t,0,28))==s.integrate(2*x,(t,0,14)))
check('fourth power ratio',s.integrate((2*x)**4,(t,0,14))==8*s.integrate(x**4,(t,0,28)))
check('continuous equal total',s.integrate(x*t/14,(t,0,28))==28*x)
check('continuous penalty ratio',s.integrate((x*t/14)**4,(t,0,28))==s.Rational(16,5)*28*x**4)
check('strict margin',s.solve_univariate_inequality(6-2*r<5,r,relational=False)==s.Interval.open(s.Rational(1,2),s.oo))
check('strict infimum excluded',(6-2*r).subs(r,s.Rational(1,2))==5)
check('tracking versus peak',s.integrate((2*t/28)**2,(t,0,28))<s.integrate(s.Rational(3,2)**2,(t,0,28)))

result=dict(problem_id="optimal-contraception-dosing-strategy-nalpcbi1010073",tool="SymPy",verified=True,checks=checks,source_sha256="c09cf4aa356ed840eddc24c1294154b2508de07882cadd7d45651e67e5b918d1")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
