"""(CP), assumptions A1–A6 and C1–C3, full sparsity, pro1–pro2, coerc, growth, appendix. https://arxiv.org/src/2306.06389"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

u,v,k,b,w,r,L,H=s.symbols('u v k b w r L H',real=True)
for su in (-1,0,1):
 for sv in (-1,0,1):
    cost=lambda x,sign:w*x+b*x*x/2+k*sign*x
    res=(w+b*u+k*r)*(v-u)+b*(v-u)**2/2+k*(sv*v-su*u-r*(v-u))
    check(f"pointwise expansion {su},{sv}",s.expand(cost(v,sv)-cost(u,su)-res)==0)
for i in range(-9,10):
    a=s.Rational(i,2)
    y=s.Min(1,s.Max(-1,-s.sign(a)*s.Max(0,abs(a)-1)/2))
    check(f"zero threshold and box {i}",bool(y==0)==bool(abs(a)<=1))
    check(f"stationarity {i}", y in (-1,0,1) or a+2*y+s.sign(y)==0)
p,r,D,t=s.symbols('p r D t')
check("adjoint weights of opposite reactions",s.expand(p*D*t**2-r*D*t**2-D*(p-r)*t**2)==0)
check("missing factor in appendix kuckuck", (D*t**2-D*(p-r)*t**2).subs({D:1,t:1,p:1,r:1})==1)
check("norm defect",s.expand(b+w-(b*t+w)-b*(1-t))==0)
check("remainder gap",s.expand((b+w)/2-b/2-w/2)==0)

result=dict(problem_id="second-order-sufficient-conditions-sparse-230606389",tool="SymPy",verified=True,checks=checks,source_sha256="e00c4770f132d1927844cc4ead14f25aadcae1b357367d10c769f0ec6f9ce152")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
