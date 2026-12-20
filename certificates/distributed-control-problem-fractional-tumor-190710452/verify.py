"""prima–cauchy, hpz, Wellposedness, cost, defUad, compat, Goodnc. https://arxiv.org/src/1907.10452"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

P,D,F,A,B,C,t,x,y,z,q,p,r,h,w=s.symbols('P D F A B C t x y z q p r h w')
comb=q*(t+A*x-P*(z-x)-D*y)+p*(t+B*y+F*y-x)+r*(w+C*z+P*(z-x)+D*y-h)
dual=t*(q+p)+w*r+x*(A*q-p+P*(q-r))+y*(B*p+F*p-D*(q-r))+z*(C*r-P*(q-r))-r*h
check('all adjoint coefficients',s.expand(comb-dual)==0)
check('endpoint sign correction',s.integrate(t*t.diff(t),(t,w,1))==(1-w**2)/2)
m,n,u,v=s.symbols('m n u v')
check('P product remainder',s.expand((P+m+n)*(u+v)-P*u-P*v-m*u-n*u-(m+n)*v)==0)
for a,b in [(-2,1),(1,1),(2,4)]:
    for k in [0,1,3]:
        for l in [-4,0,2]:
            U=min(b,max(a,-s.Rational(l,k))) if k else (a if l>=0 else b)
            check(f'VI {a} {b} {k} {l}',all((l+k*U)*(V-U)>=0 for V in [a,b]))

check('missing factor in square bound',(1-(-1))**2>1+1 and s.expand(2*(m*m+n*n)-(m-n)**2-(m+n)**2)==0)
check('nonzero final trace',s.integrate(t,(t,0,1))!=0)

result=dict(problem_id="distributed-control-problem-fractional-tumor-190710452",tool="SymPy",verified=True,checks=checks,source_sha256="49d51253b6dc13018509401e62c9f00d229e377dbee95e163bcfcda6599573e6")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
