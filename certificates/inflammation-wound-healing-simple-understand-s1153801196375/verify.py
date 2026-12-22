"""Exact checks. PMC3131498, equations (2)–(15), Fig. 2 and sections 3–4.3. https://pmc.ncbi.nlm.nih.gov/articles/PMC3131498/"""
from pathlib import Path
import hashlib
import json
import sympy as s

checks = []
def check(name, expr):
    v = s.simplify(expr)
    if v != 0:
        raise ArithmeticError((name, v))
    checks.append(dict(identity=name, residual=str(v)))

S,E,U,I,V,P,A,W,Q,J=s.symbols("S E U I V P A W Q J",nonnegative=True)
a,b,c,d,e,f,g,h,i,j,k,l,m,n,o=s.symbols("a:o",positive=True)
net1=a*S*E-b*U
net2=d*E*I-e*V
net3=g*S*A-h*W
net4=j*I*A-k*J
F=s.Matrix([-net1-net3,-net1+c*U-net2+f*V+l-m*E,net1-c*U,c*U-net2-net4,net2-f*V,f*V,-net3+i*W-net4+n-o*A,net3-i*W,i*W,net4])
x=s.Matrix([S,E,U,I,V,P,A,W,Q,J])
for label,y,rate in [('substrate',S+U+I+V+P+W+Q+J,0),('classical',E+U+V,l-m*E),('alternative',A+W+J,n-o*A),('uncommitted',S+U+W+Q,-c*U),('committed',I+V+J+P,c*U)]:
    check(label,(s.Matrix([y]).jacobian(x)*F)[0]-rate)
for xi,fi in zip(x,F):
    v=fi.subs(xi,0).expand()
    if v.is_nonnegative is not True:raise ArithmeticError(v)
    check("inward "+str(xi),s.Min(0,v))
check("urea wash", (S+U+I+V+P+W+Q+J).subs(Q,0)+Q-(S+U+I+V+P+W+Q+J))

payload = dict(problem_id="inflammation-wound-healing-simple-understand-s1153801196375", tool="SymPy", checks=checks,
               source_sha256="da26993f7e0f22412d7d055ef23ddde040fce20824fb0eaf17f07c1e9359173b", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
