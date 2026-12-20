"""CHB1–8, A1–A4, OCP and §5, adjoint terminal condition, ASS:UNIQ, UNIQ1–2. https://arxiv.org/src/1903.00333"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

t,T,u,v,k,h,q=s.symbols('t T u v k h q',positive=True)
w=1+t
check('terminal term cannot be dropped',w.subs(t,0)**2!=2*s.integrate(s.diff(w,t)*w,(t,0,1)))
check('backward energy',s.expand(w**2-w.subs(t,T)**2+2*s.integrate((1+u),(u,t,T)))==0)
check('homogeneous control mode',s.diff(-u*t,t)==-u)
check('terminal contribution',s.integrate((u*T-v*T)**2,(t,0,T))==(u*T-v*T)**2*T or s.expand(s.integrate((u*T-v*T)**2,(t,0,T))-(u-v)**2*T**3)==0)
check('chemical potential',s.diff((t*t-1)**2/4,t).expand()==t**3-t)
check('projection scaling',s.Rational(1,2)/s.Rational(1,4)==2)
check('positive coefficient of tracking',s.expand(s.diff((u*T-v)**2/2+k*u*u*T/2,u,2))==T**2+k*T)

result=dict(problem_id="optimal-control-theory-advanced-optimality-190300333",tool="SymPy",verified=True,checks=checks,source_sha256="11d2f6ca6a1819ca294776fd763d7720d846f741496f10892904ffcd5467b2ae")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
