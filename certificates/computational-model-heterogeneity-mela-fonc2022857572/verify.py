"""Exact checks. PMC9046868, equation (1), Figs. 1–4. https://pmc.ncbi.nlm.nih.gov/articles/PMC9046868/"""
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

a,b,g,h,p,q,F,J=s.symbols('a b g h p q F J',positive=True)
A=g*a+F-J
B=h*b-F+J
check("all cells",A+B-g*a-h*b)
check("share rate",(A*(a+b)-a*(A+B))/(a+b)**2-(F-J)/(a+b)-a*b*(g-h)/(a+b)**2)
check("same resistant trajectory",A.subs({F:F+p*a,g:g-p},simultaneous=True)-A)
check("same sensitive trajectory",B.subs({F:F+p*a,h:h+p*a/b},simultaneous=True)-B)
check("log ratio", A/a-B/b-(g-h)-(F-J)*(1/a+1/b))
check("extinction boundary",A.subs(a,0)-F+J)

payload = dict(problem_id="computational-model-heterogeneity-mela-fonc2022857572", tool="SymPy", checks=checks,
               source_sha256="b5aa94f4c3b9b092958474a198bbdb684e43374a209e5335c3faf89bd35c7396", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
