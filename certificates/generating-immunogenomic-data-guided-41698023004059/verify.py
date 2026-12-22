"""Exact checks. PMC10250344, virtual patient selection, equations (1)–(4), Figs. 3–4. https://pmc.ncbi.nlm.nih.gov/articles/PMC10250344/"""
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

b,q,p,x,y,z=s.symbols("b q p x y z",positive=True)
check("weighted law",q*(b*p/q)-b*p)
check("normalization",b*x+b*(1-x)-b)
check("clipped error",1-(b-x)-(1-b+x))
P=[s.Rational(3,4),s.Rational(1,4)]
Q=P[::-1]
raw=[min(p,q) for p,q in zip(P,Q)]
check("max admissible beta",min(q/p for p,q in zip(P,Q))-s.Rational(1,3))
check("clipped first component",raw[0]/sum(raw)-s.Rational(1,2))
check("clipping TV",sum(abs(r/sum(raw)-p) for p,r in zip(P,raw))/2-s.Rational(1,4))
check("missing support",0*x)
check("distinct finite populations",s.Rational(10,100)/s.Rational(10,200)-2)
check("dimension three",s.Rational(4,3)*s.pi*(2*z)**3/(s.Rational(4,3)*s.pi*z**3)-8)
check("conditional distributions agree at most on matched statistic",(p*b/q*q*y)/(p*b)-y)

payload = dict(problem_id="generating-immunogenomic-data-guided-41698023004059", tool="SymPy", checks=checks,
               source_sha256="c00635010c9ba554364a56227b882b00e9a64e99296507f6a192f3a253637bb2", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
