"""Exact checks. PMC7293198, 12248_2020_450_MOESM1_ESM.docx, supplementary equations (1)–(12). https://pmc.ncbi.nlm.nih.gov/articles/PMC7293198/"""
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

a,b,c,d,g,e,F=s.symbols("a b c d g e F",positive=True)
u=2*a*F/b
v=c*u/(2*b)
states=[[F,F*d/e,F*g/e],[u,u*d/e,u*g/e],[v,v*d/e,v*g/e]]
Z=(1+2*a/b+a*c/b**2)*(1+(d+g)/e)
for i,row in enumerate(states):
    check("effector detailed balance "+str(i),d*row[0]-e*row[1])
    check("regulatory detailed balance "+str(i),g*row[0]-e*row[2])
for j in range(3):
    check("first arm "+str(j),2*a*states[0][j]-b*states[1][j])
    check("second arm "+str(j),c*states[1][j]-2*b*states[2][j])
check("all species",sum(map(sum,states))-Z*F)
x,A,B,K=s.symbols("x A B K",positive=True)
H=x**3/(x**3+K**3)
p=B*x**2/(1+A*x+B*x**2)
check("bivalent fraction",s.diff(p,x)-B*x*(2+A*x)/(1+A*x+B*x**2)**2)
check("Hill slope",x*s.diff(H,x)-3*H*(1-H))
check("ratio of ternaries",states[2][1]*g-states[2][2]*d)
check("saturation",s.limit(p,x,s.oo)-1)

payload = dict(problem_id="quantitative-systems-pharmacology-mode-12248020004503", tool="SymPy", checks=checks,
               source_sha256="9944e626fbdb6d6b69d74a65be13a706e20379d989f22b1640859f4608e17099", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
