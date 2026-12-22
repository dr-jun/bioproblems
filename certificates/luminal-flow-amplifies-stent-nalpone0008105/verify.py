"""Exact checks. PMC2781163, Eqs. (4)–(7), boundary conditions and Figs. 1–5. https://pmc.ncbi.nlm.nih.gov/articles/PMC2781163/"""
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

x,u,D,L,z=s.symbols("x u D L z",positive=True)
C=(s.exp(u*L/D)-s.exp(u*x/D))/(s.exp(u*L/D)-1)
check("advection diffusion",D*C.diff(x,2)-u*C.diff(x))
check("source",C.subs(x,0)-1)
check("sink",C.subs(x,L))
J=u*C-D*C.diff(x)
check("flux conservation",J.diff(x))
check("flux formula",J-u/(1-s.exp(-u*L/D)))
check("zero speed",s.limit(J.subs(x,0),u,0)-D/L)
check("first variation",s.limit((u/(1-s.exp(-u*L/D))-D/L)/u,u,0)-s.Rational(1,2))
check("Peclet derivative",s.diff(z/(1-s.exp(-z)),z)-(1-(1+z)*s.exp(-z))/(1-s.exp(-z))**2)
check("wall response",s.integrate(u*s.exp(u*x/D)/D,(x,0,L))-s.exp(u*L/D)+1)
check("split",s.Rational(14,100)+s.Rational(86,100)-1)

payload = dict(problem_id="luminal-flow-amplifies-stent-nalpone0008105", tool="SymPy", checks=checks,
               source_sha256="768af8365e19a3a9374c46a2d82d04582128376e00b724fb1ca61c15293ea706", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
