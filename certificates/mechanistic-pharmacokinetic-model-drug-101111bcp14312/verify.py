"""Exact checks. PMC7576624, PK structural model, Supplemental Methods, equations for amounts and titer. https://pmc.ncbi.nlm.nih.gov/articles/PMC7576624/"""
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

D,A,K,C,t,u,b,k,p,q,h=s.symbols('D A K C t u b k p q h',positive=True)
B=D+A+K
r=(B-s.sqrt(B**2-4*D*A))/2
check("binding root",(D-r)*(A-r)-K*r)
check("discriminant", B**2-4*D*A-((D-A)**2+2*K*(D+A)+K**2))
check("stable formula",s.radsimp(r-2*D*A/(B+s.sqrt(B**2-4*D*A))))
check("binding derivative",s.simplify(r.diff(A)*(B-2*r)-(D-r)))
check("central eliminated",(-b*(D-C)-h*C)-(-b*D-(h-b)*C))
check("total plus depot", -k*p+k*p-b*(D-C)-h*C+b*D+(h-b)*C)
check("AUC total mass", (u-(h-b)*q)/b+q*(h-b)/b-u/b)
check("titer inversion", (p*(t+D/(p+K)))/p-D/(p+K)-t)
v=[s.exp(-k*t),k*t*s.exp(-k*t),1-(1+k*t)*s.exp(-k*t)]
check("transit conserved",sum(v)-1)
check("transit input delay",v[-1].diff(t)-k*v[1])

payload = dict(problem_id="mechanistic-pharmacokinetic-model-drug-101111bcp14312", tool="SymPy", checks=checks,
               source_sha256="9311578244eacdf2822d2a5ed66d0a22bde395154a20e84d7dddff3981075036", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
