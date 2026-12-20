"""Eqs. (1)–(8), Fig. 4 definitions of τ, D−P+ to D+P−. https://pmc-oa-opendata.s3.amazonaws.com/PMC6510448.1/PMC6510448.1.xml"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

a,b,c,d,z=s.symbols('a b c d z',positive=True)
q=z+a+b
D=a*b*(1/(z+b+c)+1/(z+a+d))/q
R=(a*c/(z+b+c)+b*d/(z+a+d))/q
G=s.Matrix([[-a-b,a,b],[c,-b-c,0],[d,0,-a-d]])
v=s.Matrix([0,b,a])
check('transient row balance',G*s.ones(3,1)+v==s.zeros(3,1))
check('first entry transform',s.cancel(((z*s.eye(3)-G).inv()*v)[0]-D/(1-R))==0)
check('total mass',s.cancel((D+R).subs(z,0))==1)
one={a:1,b:1,c:1,d:1}
F=s.factor((D/(1-R)).subs(one))
check('unit-rate mean',-s.diff(F,z).subs(z,0)==2)
check('unit printed transform at one',s.Rational(4,9)!=F.subs(z,1) and F.subs(z,1)==s.Rational(2,7))
t=s.symbols('t',positive=True)
check('coincident rates',s.limit((s.exp(-a*t)-s.exp(-b*t))/(b-a),b,a)==t*s.exp(-a*t))
check('printed normalization at unit rates',s.integrate(4*t*s.exp(-2*t),(t,0,s.oo))==1)

result=dict(problem_id="multiscale-model-epigenetic-heterogene-nalpcbi1006592",tool="SymPy",verified=True,checks=checks,source_sha256="c1dac83e7784dd898d0d27321fd8b90b43f03f5b8675c4dfd256c60e3282b36f")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
