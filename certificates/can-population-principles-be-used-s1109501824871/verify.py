"""Exact algebra for Step 1, Eqs. (1)–(9), Fig. 2 and Step 2 design."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = {}

def check(name, condition):
    if not bool(condition) or name in checks:
        raise ValueError(name)
    checks[name] = True

def zero(name, value):
    check(name, s.cancel(value) == 0)

R = s.Rational
D,w,t,Rn=s.symbols("D w t R", positive=True)
y=((w+1)*s.exp(w*t/(2*D))+(w-1)*s.exp(-w*t/(2*D)))/(2*w)
zero("inflow value",y.subs(t,0)-1)
zero("inflow derivative",y.diff(t).subs(t,0)-1/(2*D))
zero("Sturm equation", -D*y.diff(t,2)+w**2*y/(4*D))
delta=D*(y.diff(t)+y/(2*D)).subs(t,1)
zero("outflow",delta-((1+w)**2*s.exp(w/(2*D))-(1-w)**2*s.exp(-w/(2*D)))/(4*w))
zero("normalization",delta.subs(w,1)*s.exp(-1/(2*D))-1)
a,b,c=1,2,3
f=1/((1+a*Rn)*(1+b*Rn)*(1+c*Rn))
p=[v*Rn/(1+v*Rn) for v in (a,b,c)]
A=sum(p)
B=sum(v**2 for v in p)
zero("elasticity",-Rn*f.diff(Rn)/(1-f)-A*f/(1-f))
zero("strict derivative",Rn*s.diff(A*f/(1-f),Rn)-f*((A-B)*(1-f)-A**2)/(1-f)**2)
zero("product",s.prod(1-j for j in p)-f)

out = dict(problem_id="can-population-principles-be-used-s1109501824871", tool="SymPy", verified=True, checks=checks,
           source_sha256="bff53e2fe061a6c33c703060ac6df25c11dee1c1205ac7e85363bc516431e200", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
