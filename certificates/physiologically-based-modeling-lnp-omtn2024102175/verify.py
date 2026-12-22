"""Exact checks. PMC10992703, Appendix, Model Equations, pharmacodynamic model. https://pmc.ncbi.nlm.nih.gov/articles/PMC10992703/"""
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

z,k,r,d,h,t=s.symbols('z k r d h t',positive=True)
F=k*h/((z+k)*(z+r)*(z+d))
check("zero-frequency area",F.subs(z,0)-h/(r*d))
check("normalized mean delay",-s.diff(F,z).subs(z,0)/F.subs(z,0)-1/k-1/r-1/d)
check("delay variance",s.diff(s.log(F),z,2).subs(z,0)-1/k**2-1/r**2-1/d**2)
check("permutation ambiguity", F-F.subs({r:k,k:r,h:k*h/r},simultaneous=True))
check("double root limit",s.limit((s.exp(-k*t)-s.exp(-r*t))/(r-k),r,k)-t*s.exp(-k*t))
p=k*h*t**2*s.exp(-k*t)/2
check("triple root",s.diff(p,t)+k*p-h*k*t*s.exp(-k*t))
check("triple root peak",p.diff(t).subs(t,2/k))

payload = dict(problem_id="physiologically-based-modeling-lnp-omtn2024102175", tool="SymPy", checks=checks,
               source_sha256="381a000f92f4a7a47d20f8453eddb2f7be62ee176742b0ce558d64ef5f6f6601", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
