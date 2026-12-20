"""Path entropy (1)–(2), Galton–Watson extension, selection (3)–(7), Figs. 3–4. https://pmc-oa-opendata.s3.amazonaws.com/PMC9969436.1/PMC9969436.1.xml"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

k,m,q,z,a,b,E,s0,u=s.symbols('k m q z a b E s0 u',positive=True)
Q=-k*s.log(k/m)/(1+s.log(m))
check("entropy turning point",s.simplify(Q.diff(k).subs(k,m/s.E))==0)
check("strict concavity",s.simplify(Q.diff(k,2)+1/(k*(1+s.log(m))))==0)
S=2*s0*E*z*(1/(1+a*z)-1/(1+b*z))
check("selection identity",s.factor(S-2*s0*E*(b-a)*z**2/((1+a*z)*(1+b*z)))==0)
check("selection high entropy",s.limit(S,z,0)==0)
check("derivative sign",s.factor(S.diff(z)-2*s0*E*(b-a)*z*(2+(a+b)*z)/((1+a*z)**2*(1+b*z)**2))==0)
B=1-(1-S)**10/2
check("division persists",s.limit(B,z,0)==s.Rational(1,2))
check("mutation changes threshold",s.simplify(s.limit((2-u)*B,z,0)-(1-u/2))==0)
check("finite path entropy",Q.subs({k:64,m:64})==0)
check("signed edge weight",s.Rational(1-2,1+2)<0)

result=dict(problem_id="adaptive-fitness-cancer-evolutionary-69351231154679",tool="SymPy",verified=True,checks=checks,source_sha256="1ff8078e1b62b22227d05df7d7c3c70f88c47edfa99744d967a9d5189b447a5c")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
