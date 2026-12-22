"""Exact checks. PMC9036243, Appendix A Eqs. (A1)–(A15) and SUV. https://pmc.ncbi.nlm.nih.gov/articles/PMC9036243/"""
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

C,R,K,x,y=s.symbols("C R K x y",positive=True)
z=C-R-K
D=s.sqrt(z*z+4*C*K)
f=(z+D)/2
check("positive free root",f*f-z*f-C*K)
check("mass action",s.cancel(s.together(f+R*f/(K+f)-C)))
check("stable conjugate",s.expand(f*(D-z))-2*C*K)
check("negative root product",(z-D)/2*f+C*K)
check("derivative in load",s.diff(f,C)-(K+f)/D)
check("derivative in receptor",s.diff(f,R)+f/D)
check("affinity derivative",s.diff(f,K)-(C-f)/D)
check("FcRn fraction",(R*x/(x+K))/(x+R*x/(x+K))-R/(x+K+R))
check("zero receptor",s.sqrt((C-K)**2+4*C*K).simplify()**2-(C+K)**2)
a,b,c,d,e,g=s.symbols("a b c d e g")
check("internal fluxes",a-b-c+d+b-e-g+e-d-x-(a-c-g-x))

payload = dict(problem_id="physiologically-based-pharmacokinetic-0antib11020028", tool="SymPy", checks=checks,
               source_sha256="9c5a6a4c3b67113b98a0116da8727e5f8fb44dcae545dd3032bca18766a0292c", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
