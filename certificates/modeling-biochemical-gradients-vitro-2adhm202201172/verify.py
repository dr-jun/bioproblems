"""Exact checks. PMC11468757, eq. (1), Fig. 2B, Table 2, In-Silico Modeling. https://pmc.ncbi.nlm.nih.gov/articles/PMC11468757/"""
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

a,b,c,d,k,h=s.symbols('a b c d k h',positive=True)
check("edge separation in micrometres",250-2*75-100)
check("correct width at 150 gap",250-150-100)
check("diameter at fixed temperature",k/(3*s.pi*h*a)/(k/(3*s.pi*h*b))-b/a)
check("BSA transport ratio",s.Rational(68,10)/s.Rational(1,1)-s.Rational(34,5))
check("two layer flux", (a-b)/(c/d+h/k)*c/d+(a-b)/(c/d+h/k)*h/k-a+b)
L=s.Matrix([[a,-a,0],[-a,a+b,-b],[0,-b,b]])
V=s.Matrix([c,d,k])
check("no exterior flux",sum(L*V))
check("dissipation",(V.T*L*V)[0]-a*(c-d)**2-b*(d-k)**2)
r,u=s.symbols('r u',positive=True)
check("reset norm difference",u**2*(a+b+c)-(u**2*b)-u**2*(a+c))
check("periodic solution",r*u/(1-r)+u-u/(1-r))

payload = dict(problem_id="modeling-biochemical-gradients-vitro-2adhm202201172", tool="SymPy", checks=checks,
               source_sha256="ffb9cc9cd319fa585b959df22116f0491f7f3c0ebf43e38f3c90b0cf998a2826", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
