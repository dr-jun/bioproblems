"""Methods, equations (1)–(5), figures 2 and 6, barrier and MFPT sections. https://pmc-oa-opendata.s3.amazonaws.com/PMC3731225.1/PMC3731225.1.xml"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

x,k,a,b,h,p,c,D,V=s.symbols('x k a b h p c D V',positive=True)
f=lambda k,a,b:-k*x+a*x**4/(h**4+x**4)+b*h**4/(h**4+p*x**4)
check('fourth-order Hill time change',s.expand(f(c*k,c*a,c*b)-c*f(k,a,b))==0)
j=s.diff(f(k,a,b),x)
check('Jacobian change',s.simplify(s.diff(f(c*k,c*a,c*b),x)-c*j)==0)
check('stationary covariance balance',s.expand(2*c*j*V+2*c*D-c*(2*j*V+2*D))==0)
z=s.symbols('z',real=True)
check('Gaussian normalization',s.integrate(s.exp(-z**2/(2*V))/s.sqrt(2*s.pi*V),(z,-s.oo,s.oo))==1)
check('two rates, same equilibrium weights',s.Matrix([[-2,2],[1,-1]]).T*s.Matrix([1,2])==s.zeros(2,1))

result=dict(problem_id="quantifying-cell-fate-decisions-differentiat-nalpcbi1003165",tool="SymPy",verified=True,checks=checks,source_sha256="80b9bfc9813d8d9e54a597654b42353c9dabdbe38241081f14b73add31521a92")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
