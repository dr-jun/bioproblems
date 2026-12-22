"""Exact checks. PMC6662550, Eqs. (1)–(4), Table 3, Fig. 3 and covariate analysis. https://pmc.ncbi.nlm.nih.gov/articles/PMC6662550/"""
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

p,x,y,i,j=s.symbols('p x y i j',positive=True)
f=lambda a,b:p*(1+a*x)*(1+b*y)
check("rank-one hypothesis",f(0,0)*f(1,1)-f(0,1)*f(1,0))
check("interaction under multiplication",f(1,1)+p-f(1,0)-f(0,1)-p*x*y)
check("single factor",f(i,0)-p-p*x*i)
check("positive-log effect",s.log(f(1,0)/p)-s.log(1+x))
check("raw multiplier",s.Rational('3.34')*s.Rational('6.69')-s.Rational('22.3446'))
check("clearance scale",s.Rational('0.598')*s.Rational('3.34')-s.Rational('1.99732'))
# Standard chi-square(1) CDF squared. Adjacent alternating exponential
# integrals of orders 45/46 enclose the integral on [0,1].
def sqcdf(z,k,pi):
    v=sum((-z/2)**i/(s.factorial(i)*(2*i+1)) for i in range(k+1))
    return 2*z*v*v/pi
for lo,hi,t in [('3.84','3.85','0.95'),('7.87','7.88','0.995'),('10.82','10.83','0.999')]:
    check("left bracket "+lo,int(not sqcdf(s.Rational(lo),46,s.Rational('3.1415926'))<s.Rational(t)**2))
    check("right bracket "+hi,int(not sqcdf(s.Rational(hi),45,s.Rational('3.1415927'))>s.Rational(t)**2))
check("both retained",int(min(6415,3269)<=1083))

payload = dict(problem_id="interaction-sex-organic-anion-101111cts12630", tool="SymPy", checks=checks,
               source_sha256="d22098f17cf9af30777b6da0f22b60d744fbc699245e9821c9f3f470fbed638c", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
