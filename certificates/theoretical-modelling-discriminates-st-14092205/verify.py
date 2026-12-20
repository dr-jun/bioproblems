"""Methods and Model eq:one, Deterministic Hypothesis and Stochastic Hypothesis. https://arxiv.org/src/1409.2205"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

x,k,K,r,t,L,B,D,c=s.symbols('x k K r t L B D c',positive=True)
y=s.symbols('y',positive=True)
H=lambda a,b:a**4/(K**4+a**4)+B/(K**4+b**4)-k*a
f=s.Matrix([H(x,y),H(y,x)])
J=f.jacobian([x,y]).subs(y,x)
check('symmetric modes',all(s.simplify(J*s.Matrix([1,j])-(J[0,0]+j*J[0,1])*s.Matrix([1,j]))==s.zeros(2,1) for j in [-1,1]))
check('transverse derivative',s.simplify(J[0,0]-J[0,1]+k-4*x**3*(K**4+B)/(K**4+x**4)**2)==0)
check('clock change',s.simplify((L+(B-L)*s.exp(-r*t)).subs(t,c*t)-(L+(B-L)*s.exp(-c*r*t)))==0)
check('diffusion clock',s.simplify((s.sqrt(2*D*c))**2-2*c*D)==0)
check('switch prefactor ambiguity',s.simplify((L*s.exp(k*B)).subs({L:L*s.exp(-k),B:B+1})-L*s.exp(k*B))==0)
check('nongradient example',s.simplify((f[0].diff(y)-f[1].diff(x)).subs({K:1,B:1,x:1,y:2}))!=0)

result=dict(problem_id="theoretical-modelling-discriminates-st-14092205",tool="SymPy",verified=True,checks=checks,source_sha256="df01a88299914b498b550a0ced92cf2a7dddaada5ca60b88bcc7a038e6250b38")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
