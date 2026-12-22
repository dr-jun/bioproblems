"""Exact checks. PMC2832896, equation (5), spline reconstruction and training, publisher PDF. https://pmc.ncbi.nlm.nih.gov/articles/PMC2832896/"""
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

c,k,p,d,x,K,r,m=s.symbols('c k p d x K r m', positive=True)
for j in (0,1):
    G=k*p**(4*j)/(K**4+p**4)
    check("scale "+str(j),G.subs({p:r*p,K:r*K,k:k*r**(4-4*j)},simultaneous=True)-G)
    check("sensitivity nullspace "+str(j),p*G.diff(p)+K*G.diff(K)+(4-4*j)*k*G.diff(k))
    check("known-rate inverse "+str(j),((G*K**4)/(k-G) if j else k/G-K**4)-p**4)
    check("zero activity "+str(j),G.subs(p,0)-(0 if j else k/K**4))
check("spline curvature",s.diff(r*(c+k*x+d*x**2+m*x**3),x,2)-r*(2*d+6*m*x))

payload = dict(problem_id="quantitative-model-inferring-dynamic-86147121051136", tool="SymPy", checks=checks,
               source_sha256="8c08822384250a10b51367b36c3c45fbf2d28ca7f431c852deb60e70245f5f7f", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
