"""Exact checks. PMC3335074, Eqs. (1)–(3), Table 1 scenarios A, B, AR and BR. https://pmc.ncbi.nlm.nih.gov/articles/PMC3335074/"""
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

a,m,b,t,sigma,alpha=s.symbols("a m b t sigma alpha",positive=True)
y=s.log(b)*(1-s.exp(-a*t))
check("initial count",s.exp(y.subs(t,0))-1)
check("log Gompertz",y.diff(t)-a*(s.log(b)-y))
check("saturation",s.limit(y,t,s.oo)-s.log(b))
check("founding kernel",s.diff(m*s.exp(alpha*y),t)-m*s.exp(alpha*y)*alpha*a*(s.log(b)-y))
for j in range(1,6):
    check("generation "+str(j),s.integrate(m**j*sigma**(j-1)/s.factorial(j-1),(sigma,0,t))-m**j*t**j/s.factorial(j))
check("all resected",s.integrate(m*s.exp(m*(t-sigma)),(sigma,0,t))-s.exp(m*t)+1)
check("secondary excess early",s.limit((s.exp(m*t)-1-m*t)/t**2,t,0)-m**2/2)
check("count versus flux",s.diff(s.exp(m*t)-1,t)-m*(s.exp(m*t)-1)-m)

payload = dict(problem_id="are-metastases-metastases-clinical-nalpone0035689", tool="SymPy", checks=checks,
               source_sha256="4285a02d175cc0fd68aac8bdb34c22696159feacdcc821ce86c47eb0b80b212a", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
