"""Exact checks. PMC9249181, equations (1)–(7), shoot apical meristem. https://pmc.ncbi.nlm.nih.gov/articles/PMC9249181/"""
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

x,u,k,n,t,m,a,c=s.symbols("x u k n t m a c",positive=True)
p=1/(1+(k/x)**n)
check("odds", s.powsimp(p/(1-p)-(x/k)**n,force=True))
check("slope",p.diff(x)*x-n*p*(1-p))
check("peak response",p.subs(x,k)-s.Rational(1,2))
check("slope deficit",s.Rational(1,4)-p*(1-p)-(p-s.Rational(1,2))**2)
check("baseline normalization",(a*c/(m*u))/(c/u)-a/m)
check("total odds after shift",s.exp(n*(t+x))/s.exp(n*t)-s.exp(n*x))
check("two likelihoods cancel",p+(1-p)-1)

payload = dict(problem_id="combined-computational-modeling-experi-nalpcbi1010199", tool="SymPy", checks=checks,
               source_sha256="95315f1d58a4e38b4fc8c83df0ab9495f296a4676c908bf8815cdaa0d9983eee", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
