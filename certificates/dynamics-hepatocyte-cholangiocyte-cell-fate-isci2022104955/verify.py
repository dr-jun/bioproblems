"""STAR Methods, bifurcation diagrams, three coupled equations, hysteresis and Wiener process. https://pmc-oa-opendata.s3.amazonaws.com/PMC9437857.1/PMC9437857.1.xml"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

x,y,z,L,K,n,w=s.symbols('x y z L K n w',positive=True)
H=lambda a:(K**n+L*a**n)/(K**n+a**n)
check('regulation direction',s.simplify(H(x).diff(x)-(L-1)*n*K**n*x**(n-1)/(K**n+x**n)**2)==0)
check('index residual',s.factor(s.together(H(z)-H(x)-(L-1)*K**n*(z**n-x**n)/((K**n+z**n)*(K**n+x**n))))==0)
check('unequal input',H(z).subs({L:s.Rational(1,2),K:1,z:2,n:1})==s.Rational(2,3) and H(x).subs({L:s.Rational(1,2),K:1,x:1,n:1})==s.Rational(3,4))
check('printed graph triangular',s.diff(H(y)*H(z)**2,x)==0)
check('intended graph feedback',s.diff(H(y)*H(z)*H(x),x)!=0)
a,b,c,d,t=s.symbols('a b c d t')
check('closed two dimensional block',s.expand(s.Matrix([[a,b],[c,d]]).charpoly(t).as_expr()-(t**2-(a+d)*t+a*d-b*c))==0)
check('increment convention',s.simplify((w*s.sqrt(t))**2-w**2*t)==0)

result=dict(problem_id="dynamics-hepatocyte-cholangiocyte-cell-fate-isci2022104955",tool="SymPy",verified=True,checks=checks,source_sha256="8af00d7ab530e82fec97fa6897123e5844251625b79d6a4b1d6a35ba4e2a6b18")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
