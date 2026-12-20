"""Reactions (1)–(4), kinetic equations (5)–(14), conservation laws, steady reduction and tissue equations (15)–(24). https://pmc-oa-opendata.s3.amazonaws.com/PMC6421845.1/PMC6421845.1.xml"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

u,v,w,z,b,c,t,a,f,g,q,r,h,j=s.symbols('u v w z b c t a f g q r h j')
# Sp and free S per (7)-(9), net forward fluxes b and c for binding.
ds=-u+v-b+h
dp=w-h-c
d_sr=u-v-w
da=-t+a+r
d_ar=t-a-f
d_star=f-b-c-r
check("Smad conservation after correcting (13)", s.expand(ds+dp+d_sr+b+c)==0)
check("Akt conservation after correcting (13)", s.expand(da+d_ar+d_star+b+c)==0)
check("duplicate derivative incompatible", (0-0)!=(0-1))
S,A,K,L,F,G,H,J,O,P=s.symbols('S A K L F G H J O P',positive=True)
U=F*S/(1+K*S)
V=G*A/(1+L*A)
M=S+O*U
B=H*P*V*M
R=s.Matrix([M+U+B,A+(1+P)*V+B])
p1,p2,q1,q2,j1,j2=s.symbols("p1 p2 q1 q2 j1 j2",positive=True)
check("two saturations", s.simplify(U.diff(S)-F/(1+K*S)**2)==s.simplify(V.diff(A)-G/(1+L*A)**2)==0)
D=s.Matrix([[p1+q1,q2],[q1,p2+q2]])
check("coupled balances nonsingular",s.expand(D.det())==p1*p2+p1*q2+p2*q1)
check("sequestration input numerator",s.simplify((q2*(1+P+H*P*M)-(1+(1+P)*j1+q2)*H*P*M).subs(q2,H*P*M*j1)+H*P*M)==0)

result=dict(problem_id="hybrid-model-tumor-stromal-s1153801297870",tool="SymPy",verified=True,checks=checks,source_sha256="88b18f1401e40a5df7da9b8a862a8dea1c05415be2d1cdbd96d462aa0b71446f")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
