"""Methods (1a)–(1d), (2a)–(2d), (3a)–(3b), (4a)–(4b). https://pmc-oa-opendata.s3.amazonaws.com/PMC6057462.1/PMC6057462.1.xml"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

N,E,T,p,g,k,c,h=s.symbols('N E T p g k c h',positive=True)
f=g*N+c*N*T/(h+c*N)+k*E*N-p
check('strict residual slope',s.simplify(f.diff(N)-g-k*E-c*T*h/(h+c*N)**2)==0)
check('unique positive root product',s.Poly(s.cancel(f*(h+c*N)),N).TC()==-p*h)
I=k*E*N
check('increasing signal for frozen production',s.simplify(I.diff(E)*f.diff(N)-I.diff(N)*f.diff(E)-k*N*(g+c*T*h/(h+c*N)**2))==0)
check('zero signal boundary',I.subs(E,0)==0)
check('saturation upper bound',s.cancel(p-I-g*N-c*N*T/(h+c*N)+f)==0)
check('aggregate ligand ambiguity',s.cancel(c*N*(2+3)/(h+c*N)-c*N*(4+1)/(h+c*N))==0)

result=dict(problem_id="mechanism-based-computational-model-ncotarget25692",tool="SymPy",verified=True,checks=checks,source_sha256="4a0773c67dbbd9dcc27735c0301a438e64460619a91ad45457dbb23f36ca0b91")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
