"""Exact checks. PMC6562193, Drying stress profiles and Corneocyte cohesion tests, Eqs. (1)–(3). https://pmc.ncbi.nlm.nih.gov/articles/PMC6562193/"""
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

P,E,b,h,a,r,t,q,K,v=s.symbols("P E b h a r t q K v",positive=True)
z=a+s.Rational(16,25)*h
C=8*z**3/(E*b*h**3)
G=P**2*s.diff(C,a)/(2*b)
check("energy release",G-12*P**2*z**2/(E*b*b*h**3))
check("compliance inversion",(E*b*C/8)*h**3-z**3)
check("joint scale",G.subs({a:a*t,b:b*t,h:h*t},simultaneous=True)-G/t**3)
check("log effect correction",h*s.diff(G,h)/G-(2*s.Rational(16,25)*h/z-3))
check("crack sensitivity",a*s.diff(G,a)/G-2*a/z)
check("positive correction",G-12*P**2*a**2/(E*b*b*h**3)-12*P**2*(2*a*s.Rational(16,25)*h+s.Rational(16,25)**2*h*h)/(E*b*b*h**3))
sigma=E*r*r*K/(6*(1-v)*q)
check("fixed curvature effect",q*sigma.diff(q)+sigma)
check("common scale",sigma.subs({K:t*K,q:t*q},simultaneous=True)-sigma)
check("plate thickness effect",r*sigma.diff(r)-2*sigma)

payload = dict(problem_id="sunscreen-formulation-photostability-p-brep2019100657", tool="SymPy", checks=checks,
               source_sha256="accce4c24ff5538c678b43069d6ddbfd910c10b2d782f079e2f331311b31f33e", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
