"""Exact checks. PMC4189679, thermodynamic model (1)–(14) and FGF feedback. https://pmc.ncbi.nlm.nih.gov/articles/PMC4189679/"""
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

A,B,U,F,H,L,z,m,R,a,p,r=s.symbols('A B U F H L z m R a p r',positive=True)
W=A+B*z
P=W/(U+W)
check("odds",P/(1-P)-W/U)
check("inverse",P.subs(z,(p*U/(1-p)-A)/B)-p)
check("monotonicity",s.diff(P,z)-B*U/(U+W)**2)
C=a*R*F/(H+F)
check("input slope",s.diff(C,F)-a*R*H/(H+F)**2)
check("scaling",C.subs({a:a*r,R:R/r},simultaneous=True)-C)
check("inverse input",C.subs(F,H*L/(a*R-L))-L)
check("half saturation",C.subs(F,H)-a*R/2)
check("finite limit",s.limit(C,F,s.oo)-a*R)

payload = dict(problem_id="autocrine-fgf-feedback-can-s1291801401124", tool="SymPy", checks=checks,
               source_sha256="c89c7bbab744a1970177bb06cbe38ef1105784d3761b55769f3e394d9f3d9e75", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
