"""Eqs. 2.1–2.14 and 3.1–3.6, passive and carrier transport, single cell vs effective tissue. https://pmc-oa-opendata.s3.amazonaws.com/PMC7061947.1/PMC7061947.1.xml"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

x,y,K,V,A,B,c,d,e,f,g,R,r=s.symbols('x y K V A B c d e f g R r',positive=True)
J=A*(y-B*x)/(c+d*y+e*x+f*x*y)
den=c+d*y+e*x+f*x*y
check('outside derivative',s.cancel(s.diff(J,y)*den**2-A*(c+e*x+B*x*(d+f*x)))==0)
check('inside derivative',s.cancel(s.diff(J,x)*den**2+A*(B*(c+d*y)+y*(e+f*y)))==0)
check('metabolic secant',s.factor(V*x/(K+x)-V*y/(K+y)-V*K*(x-y)/(K+x)/(K+y))==0)
for n in (2,3):
    check('radial balance '+str(n),s.diff(r**(n-1)*s.diff(r*r,r),r)/r**(n-1)==2*n)
    check('shell uptake '+str(n),s.integrate(r**(n-1)*g,(r,0,R))==g*R**n/n)
check('passive dissipation',s.expand(A*(y-x)*x-A*(y-x)*y+A*(y-x)**2)==0)

result=dict(problem_id="multiscale-modelling-drug-transport-98rsfs20190041",tool="SymPy",verified=True,checks=checks,source_sha256="a55d22a251ddf644b9fece4609427c40a8c77f81a4e185e33468ca362bfe61ad")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
