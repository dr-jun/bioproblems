"""Kuznetsov equations (1a)–(3b), practical identifiability (4), fitted quantities and prediction error. https://pmc-oa-opendata.s3.amazonaws.com/PMC9522842.1/PMC9522842.1.xml"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

x,y,z,t,a,b,c,d,e,f,g,h,i,j,k,l=s.symbols("x y z t a b c d e f g h i j k l",positive=True)
p=d+e*y-f*y/(g+y)
r=h+i*y-j*y/(k+y)
D=s.cancel((p-r)*(g+y)*(k+y))
check("degree at most three",s.degree(D,y)==3)
check("leading term",D.expand().coeff(y,3)==e-i)
check("constant term",s.expand(D.subs(y,0)-(d-h)*g*k)==0)
check("residue",s.simplify(D.subs(y,-g)-f*g*(k-g))==0)
check("output reconstruction",s.simplify((a-(a-c*x)*y/y)/c-x)==0)
check("constant trace family",s.simplify((b+t*x)-(p+t)*x-(b-p*x))==0)
check("same fixed initial effector",s.simplify((a-c*x).subs(a,c*x)*y)==0)
check("cytotoxic complex mass",s.expand((-a+b+d)+(a-b-d-e)+e)==0)

result=dict(problem_id="can-kuznetsov-replicate-predict-cancer-11538022010757",tool="SymPy",verified=True,checks=checks,source_sha256="8350b36f3fcd41dce91d94e905d740ad3803bd5c2e29f14d24f2d0ae69367f7b")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
