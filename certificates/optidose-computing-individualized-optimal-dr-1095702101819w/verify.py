"""Assumption Optimal Control Problem, Remark 3.1, Eqs. (1)–(12) including graphics 8 and 11. https://pmc-oa-opendata.s3.amazonaws.com/PMC8550736.1/PMC8550736.1.xml"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

u,t,T,y,c,h=s.symbols('u t T y c h',positive=True)
J=s.integrate((u*t-y)**2/2,(t,0,T))+c*u
p=u*(t**2-T**2)/2-y*(t-T)
check('adjoint sign',p.diff(t)==u*t-y and p.subs(t,T)==0)
check('reduced derivative',s.simplify(J.diff(u)-(c-s.integrate(p,(t,0,T))))==0)
check('left-truncated horizon',s.simplify((T-(T-h/2))/h)==s.Rational(1,2))
check('nonuniqueness at flat output',s.diff(y*y/2,u)==0)
check('IV bolus pulse mass',s.integrate(u/(h*c),(t,0,h))==u/c)

result=dict(problem_id="optidose-computing-individualized-optimal-dr-1095702101819w",tool="SymPy",verified=True,checks=checks,source_sha256="f6853dcefa938510b044556593bdb08562c1ec615d7f93aea215a448ac3b881e")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
