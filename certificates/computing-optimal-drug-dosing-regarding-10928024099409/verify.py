"""Eqs. (1)–(11) and Penalty methods, fixed finite coefficient versus limit. https://pmc-oa-opendata.s3.amazonaws.com/PMC11579100.1/PMC11579100.1.xml"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

x,r,t=s.symbols('x r t',positive=True)
P=r*s.integrate((t*x)**2,(t,0,1))/2
J=1-x+P
check('continuous state violation',P==r*x*x/6)
check('interior penalty optimum',s.diff(J,x).subs(x,3/r)==0)
check('strict convexity',s.diff(J,x,2)==r/3)
check('boundary switch',s.diff(J,x).subs({x:1,r:3})==0)
check('vanishing cost gap',s.limit(J.subs(x,3/r),r,s.oo)==1)
check('zero multiplier reduction',s.expand((r*t*x)**2/(2*r)-r*(t*x)**2/2)==0)
check('finite point constraint',s.diff(1-x+r*x*x/2,x).subs(x,1/r)==0)

result=dict(problem_id="computing-optimal-drug-dosing-regarding-10928024099409",tool="SymPy",verified=True,checks=checks,source_sha256="c808f764061f05839203c31180a568fafc404edd69e2e49d2b6a127652e06f08")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
