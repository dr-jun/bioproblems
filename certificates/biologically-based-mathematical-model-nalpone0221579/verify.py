"""Exact checks. PMC6707595, (1)–(7), lineage model and repair. https://pmc.ncbi.nlm.nih.gov/articles/PMC6707595/"""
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

n,s0,m,D,b=s.symbols('n s0 m D b',positive=True)
check("progenitor recurrence",2*s0*(2**n-1)+s0-s0*(2**(n+1)-1))
check("Gaussian cutoff",-m/(m/5)+5)
check("crude tail lower bound",int(not s.Rational(1,30*3**14)>s.Rational(1,10**23)))
check("lower Mills factor",s.Rational(5,1)/(1+5**2)-s.Rational(5,26))
check("integration by parts",s.diff(-s.exp(-D**2/2)/D,D)-s.exp(-D**2/2)*(1+D**-2))
check("delay curvature",s.diff(m*s.exp(-D/b),D,2)-m*s.exp(-D/b)/b**2)
check("inverse excess time",s.simplify(-b*s.log(s.exp(-D/b))-D))

payload = dict(problem_id="biologically-based-mathematical-model-nalpone0221579", tool="SymPy", checks=checks,
               source_sha256="0405c9c379f6766cb6e35cb3ff0c3e0e1f801aff3f6d3193ff83e7e57340b30e", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
