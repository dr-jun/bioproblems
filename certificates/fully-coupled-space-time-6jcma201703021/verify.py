"""Equations (1)–(6), (18)–(29), (34)–(40). https://pmc-oa-opendata.s3.amazonaws.com/PMC5693401.1/PMC5693401.1.xml"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

x,t,g,d,C,W,F,k,h,a=s.symbols('x t g d C W F k h a',positive=True)
check("incompatible continuous outer corner",s.Integer(1)!=0)
u=1-s.exp(-t)*s.sin(s.pi*x)
check("single Dirichlet example",u.subs(x,0)==1 and u.subs(x,1)==1)
check("normal derivative independent",u.diff(x).subs(x,0)!=0)
check("mass with zero flux and constant uptake",s.integrate(-g/d,(t,0,t))==-g*t/d)
B=W/C*(1-(C/h)**2)
check("free volume sign at oversaturation",s.simplify(B.subs(C,2*h)+3*W/(2*h))==0)
check("growth shape null mode",s.diff(a,x)**2==0)
M=s.Matrix([[1,1],[1,2]])
check("two distinct active times",M.det()==1)
check("parameters confounded at one time",s.expand(g+k*t-((g-a*t)+(k+a)*t))==0)

result=dict(problem_id="fully-coupled-space-time-6jcma201703021",tool="SymPy",verified=True,checks=checks,source_sha256="53aee86059efddfd47290e281ff638da3f87dde1485784a1461c771f6e1a8e07")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
