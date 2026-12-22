"""Exact checks. PMC9050718, Eq. (1), Fig. 4a–f, order parameter and free energy of extraction. https://pmc.ncbi.nlm.nih.gov/articles/PMC9050718/"""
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

x,y,z,p,t,u=s.symbols('x y z p t u',real=True)
S=lambda w:(3*w**2-1)/2
check("vector reversal",S(x)-S(-x))
check("orthogonal",S(s.S.Zero)+s.Rational(1,2))
check("antiparallel",S(-s.S.One)-1)
check("fixed-angle witness",S(1/s.sqrt(3)))
check("uniform polar cosine",s.integrate(S(x),(x,-1,1))/2)
check("non-isotropic discrete law",(S(s.S.One)+2*S(s.S.Zero))/3)
b=(1-p)*x+p*y
check("extracted fraction difference",x-b-p*(x-y))
check("sharp lower endpoint",(x-b)/(x+s.S.Half)-p*(x-y)/(x+s.S.Half))
check("sharp upper endpoint",(b-x)/(1-x)-p*(y-x)/(1-x))
check("non-unique mixture 1",b.subs({x:s.S.Half,p:s.S.Half,y:0})-s.Rational(1,4))
check("non-unique mixture 2",b.subs({x:s.S.Half,p:s.Rational(1,4),y:-s.S.Half})-s.Rational(1,4))
check("between-condition partition",b-((1-t)*z+t*u)-(1-p)*(x-z)-p*(y-u)-(p-t)*(u-z))

payload = dict(problem_id="molecular-mechanism-skin-permeation-1039d0ra01692f", tool="SymPy", checks=checks,
               source_sha256="f6402552df3497b165f1938d6ced973465a5b16ba3469b398b662b67d6f7f64c", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
