"""Exact checks. PMC8645912, Pharmacokinetic analysis, Results and Figs. 1–2. https://pmc.ncbi.nlm.nih.gov/articles/PMC8645912/"""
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

def fits(n,t):
    return [i for i in range(n+1) if (2*t-1)*n<=2000*i<(2*t+1)*n]
for n,t,vals in [(34,643,[]),(42,735,[]),(42,643,[27]),(34,735,[25]),(30,633,[19]),(46,653,[]),(46,652,[30])]:
    check("one-place rounding "+str((n,t,vals)),int(fits(n,t)!=vals))
check("balanced accuracy orientation",(s.Rational(27,42)+s.Rational(25,34))/2-s.Rational(82,119))
c,d,h=s.symbols("c d h",positive=True)
a=c*2**((d-24)/h)
b=c*2**((24-d)/h)
check("propagation",a*2**(-d/h)-c*2**(-24/h))
check("reciprocal time direction",a*b-c**2)
check("timing equality",a.subs(d,24)-c)
check("backward extrapolation counter",a.subs({h:99,d:123})-2*c)
check("opposite exponent",b.subs({h:99,d:123})-c/2)
check("fixed-time monotone slope",s.diff(a,d)-s.log(2)*a/h)

payload = dict(problem_id="association-cabozantinib-pharmacokinet-moop2021100312", tool="SymPy", checks=checks,
               source_sha256="cb807f133e390fddb5eb44898f5bf67f4bf08a5dd55e80e392ae22b7d19852ce", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
