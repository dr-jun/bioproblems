"""Exact checks. PMC6155683, sections 2.4 and 3.9, Eqs. (1)–(2), Tables 1, 3, 4. https://pmc.ncbi.nlm.nih.gov/articles/PMC6155683/"""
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

A=[[7159,6961,9663,29984,2702,1663,14006,4727],[1185,1140,1890,5024,537,310],[53743,3184,1277,5902],[28560,1172,5011,1957]]
W=[[9,9,13,39,4,2,18,6],[12,11,19,50,5,3],[84,5,2,9],[78,3,14,5]]
for z,a,w,total,B in zip(["ZJ CR","FZJ CR","ZJ EF","FZJ EF"],A,W,[76865,10086,64106,36700],[79050,11378,64061,36820]):
    check(z+" nominal weight sum",sum(w)-100)
    check(z+" infinite area sum cents",sum(a)-total)
    for i,(x,v) in enumerate(zip(a,w)):
        check(z+" weight rounding "+str(i),max(0,2*abs(100*x-v*total)-total))
    n=len(a)
    Q=sum(x*x for x in a)
    check(z+" dispersion",n*Q-total**2-sum((x-y)**2 for i,x in enumerate(a) for y in a[i+1:]))
    check(z+" fixed linear extrapolation gap beyond rounding",int(2*abs(total-B)<=n+1))
    check(z+" mean-weight area",sum(s.Rational(x,total)*x for x in a)-s.Rational(Q,total))
for z,w,v in zip(['CR','EF'],[A[0],A[2]],[A[1],A[3]]):
    check(z+" aggregate exposure ranking",int(sum(w)<=sum(v)))
    check(z+" weighted exposure ranking",int(sum(x*x for x in w)*sum(v)<=sum(x*x for x in v)*sum(w)))
x,y,t=s.symbols('x y t',positive=True)
check("simultaneous scaling",((t*x)**2+(t*y)**2)/(t*x+t*y)-t*(x*x+y*y)/(x+y))
check("sensitivity",s.diff((x*x+y*y)/(x+y),x)-(x*x+2*x*y-y*y)/(x+y)**2)

payload = dict(problem_id="pharmacokinetics-studies-12-alkaloids-ecules22020214", tool="SymPy", checks=checks,
               source_sha256="f1cb81a0a2e2ce46fe491b5ca9d05b41af88d688f4ec35653d1664b2b4480c25", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
