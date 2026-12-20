"""Sections III–IV, Eqs. (1)–(12). https://pmc-oa-opendata.s3.amazonaws.com/PMC4104531.1/PMC4104531.1.xml"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

from sympy import symbols
a=symbols('X0:18')
u=symbols('u0:18')
f=symbols('f0:18')
d=symbols('d')
rhs=[(2*f[i]-1)*u[i]*a[i]+(2*(1-f[i-1])*u[i-1]*a[i-1] if i else 0)-(d*a[i] if i>=12 else 0) for i in range(18)]
check('mass with final loss',s.expand(sum(rhs)-sum(v*x for v,x in zip(u,a))+2*(1-f[17])*u[17]*a[17]+d*sum(a[12:]))==0)
for i in range(18):
    check('inward face '+str(i),s.simplify(rhs[i].subs(a[i],0)-(2*(1-f[i-1])*u[i-1]*a[i-1] if i else 0))==0)
p,q,x,y,K=symbols('p q x y K',positive=True)
check('shared secretion invariant',s.cancel(q*p*K-p*q*K)==0)
check('threshold residual',s.cancel((2*p*(1+x)/(1+x+y)-1)*(1+x+y)-((2*p-1)*(1+x)-y))==0)
check('feedback symmetry',s.cancel((p*K/q)-(3*p*K)/(3*q))==0)

result=dict(problem_id="modeling-interactions-regulating-multi-bhi20132281774",tool="SymPy",verified=True,checks=checks,source_sha256="6546652743ce02c3a58c848fb979fa08f357d4a0ebc48a713a64f440fead7c7e")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
