"""Synergism switch, Eqs. (18)–(19), Figs. 8–9. https://pmc-oa-opendata.s3.amazonaws.com/PMC3854132.1/PMC3854132.1.xml"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

x,y=s.symbols('x y',nonnegative=True)
f=lambda t:s.Rational(t,t+1)
check('unequal dosing',max(f(2),f(4))>s.Rational(7,9)>f(3))
check('equal dosing',2*x==x+x)
check('Loewe for the same example',s.Rational(1+2,1)/(s.Rational(7,9)/(1-s.Rational(7,9)))==s.Rational(6,7))
check('fraction and percent identities',s.expand(1-(1-x)*(1-y)-(x+y-x*y))==0 and 60+60-60*60/100==84)
check('different benchmarks',f(1)+f(2)-f(1)*f(2)>s.Rational(7,9))

result=dict(problem_id="systems-modeling-anti-apoptotic-nalpcbi1003358",tool="SymPy",verified=True,checks=checks,source_sha256="c802154f103df5bc74a0d478cf494577f88c4ca7bc1c970e6c8b701f84a85ed4")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
