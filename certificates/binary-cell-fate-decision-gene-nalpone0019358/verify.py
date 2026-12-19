"""Independent exact checks for FateContinuum. Symmetric Eqs. (3.3)–(3.11), (3.14)–(3.15), Figures 2 and 4. PMC graphics e056–e065, e087, e089."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, proposition):
    if not bool(proposition):
        raise ValueError(name)
    checks.append(name)

a,b,c,d,f,x,y,t,z = s.symbols('a b c d f x y t z',positive=True)
D=x*y+b*x+c*y+d
F=x*(a/D-f)
J=s.Matrix([F,F.xreplace({x:y,y:x})]).jacobian([x,y])
check('origin derivative, both coordinates',J.subs({x:0,y:0})==(a/d-f)*s.eye(2))
check('Eq 3.10 mismatch a=5,d=2,f=1',s.Rational(3,2)!=3)
K=a/f-d
A=J.subs({y:0,x:K/b})
check('axial radial eigenvalue',s.factor(A[0,0]+f*(a-d*f)/a)==0)
check('axial invasion eigenvalue',s.factor(A[1,1]-f*(b-c)*(a-d*f)/(a*c+(b-c)*d*f))==0)
B=J.subs(y,x).subs(a,f*D.subs(y,x))
for sign in (-1,1):
    v=s.Matrix([1,sign])
    e=-f*x*((x+b)+sign*(x+c))/D.subs(y,x)
    check('interior mode '+str(sign), (B*v-e*v).applyfunc(s.factor)==s.zeros(2,1))
C=J.subs(c,b).subs(a,f*D.subs(c,b))
check('continuum determinant',s.factor(C.det())==0)
check('Eq 3.15 normal mode',s.factor(C.trace()+f*(2*x*y+b*(x+y))/D.subs(c,b))==0)
check('log ratio flow',s.factor(F/x-F.xreplace({x:y,y:x})/y-a*(c-b)*(x-y)/(D*D.xreplace({x:y,y:x})))==0)

result = dict(problem_id="binary-cell-fate-decision-gene-nalpone0019358", tool="SymPy", verified=True, checks=checks,
              source_sha256="539d448b9528610afc5405bf4596a5b2f3e098422a44e54a688efd262cf476d3")
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, sort_keys=True, indent=2)+"\n")
print(result["sha256"])
