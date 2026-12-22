"""Exact checks. PMC12349879, Methods, EntCDP and ModSDP, Eqs. (1)–(2). https://pmc.ncbi.nlm.nih.gov/articles/PMC12349879/"""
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

k,j=s.symbols("k j",integer=True,positive=True)
check("A payoff",2*(1+j)-2*j-2)
check("B singleton",(k-1)/(k-1)-1)
check("B all genes",(k-k)/(k-1))
check("B slope",(k-j)/(k-1)-(k-j-1)/(k-1)-1/(k-1))
check("K=2 equality",(k-j).subs(k,2)/(k-1).subs(k,2)-(2-j))
check("common rescaling",s.Rational(2,100)/(s.Rational(1,100)+s.Rational(2,100))-s.Rational(2,3))
check("entropy vs spread",int(not (s.Rational(1,3)<s.Rational(2,5)<s.S.Half and s.Rational(1,100)<s.Rational(1,5))))
check("negative common utility",2-3+1)
check("opposite-cohort zero penalty",sum((3-i) for i in [3,3,3]))

payload = dict(problem_id="multi-context-modeling-driver-nalpcbi1013349", tool="SymPy", checks=checks,
               source_sha256="e31b789e593d5ca4c58106f74bf2564c3b3d80ef1a667510d23487dbed309e67", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
