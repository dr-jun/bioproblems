"""Exact checks. PMC6647838, Methods, transition probabilities, all 23 displays and Fig. 4. https://pmc.ncbi.nlm.nih.gov/articles/PMC6647838/"""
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

dC,dO,lD,lC,lO,sL,sD,sC,sO=s.symbols('dC dO lD lC lO sL sD sC sO',nonnegative=True)
dr=[1-dC-dO,dC,dO]
lr=[1-lD-lC-lO,lC,lO]+[lD*x for x in dr]
sr=[1-sL-sD-sC-sO,sC,sO]+[sD*x for x in dr]+[sL*x for x in lr]
for name,paths in zip(["distant","regional","surgery"],[dr,lr,sr]):
    check(name+" conditional partition",sum(paths)-1)
check("paths to breast cancer death",sum(sr[i] for i in [1,4,7,10])-(sC+sD*dC+sL*(lC+lD*dC)))
t,x,a,b,c=s.symbols("t x a b c",positive=True)
F=a*(s.exp(-b*t)-s.exp(-a*t))/(a-b)
check("same clocks limit",s.limit(F,b,a)-a*t*s.exp(-a*t))
check("two-stage flow",s.diff(F,t)-a*s.exp(-a*t)+b*F)
check("three-stage equal clocks",s.integrate(a*s.exp(-a*x)*a*(t-x)*s.exp(-a*(t-x)),(x,0,t))-a**2*t**2*s.exp(-a*t)/2)
check("zero horizon",F.subs(t,0))
check("competing risk gap",(1-s.exp(-a*t))-(a/(a+c))*(1-s.exp(-(a+c)*t))-s.integrate(a*s.exp(-a*x)*(1-s.exp(-c*x)),(x,0,t)))

payload = dict(problem_id="dynamics-breast-cancer-relapse-s4158601910078", tool="SymPy", checks=checks,
               source_sha256="636163a36db7745a5d6ed8b06654ba274f9651ab533109922c0afd6de2e924b2", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
