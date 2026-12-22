"""Exact checks. PMC7449690, shear stress, immersed boundary and membrane model, equations (1)–(9). https://pmc.ncbi.nlm.nih.gov/articles/PMC7449690/"""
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

a,b,c,d,p,q,r,t,G,C=s.symbols('a b c d p q r t G C')
n=s.Matrix([2*a,2*b,1-a*a-b*b])/(1+a*a+b*b)
P=s.eye(3)-n*n.T
S=s.Matrix([[c,d,t],[d,p,q],[t,q,r]])
check("unit normal",n.dot(n)-1)
check("shear orthogonal",s.factor((n.T*P*S*n)[0]))
for i,e in enumerate(P*(S+p*s.eye(3))*n-P*S*n):
    check(f"isotropic shift {i}",s.factor(e))
# Invariants at principal stretches with squared stretches 1+x, 1+y.
x,y=s.symbols('x y')
I=x+y
J=(1+x)*(1+y)-1
check("Skalak squares",G*(I**2+2*I-2*J+C*J**2-x**2-y**2-C*J**2)/4)
K=s.Matrix([[a,b],[1-a,1-b]])
F=s.Matrix([p,q])
u=s.Matrix([r,t])
check("conservation on normalized pair",sum(K*F)-p-q)
check("adjoint work",u.dot(K*F)-F.dot(K.T*u))
check("parabolic wall derivative",s.diff(c*(1-(a/b)**2),a).subs(a,b)+2*c/b)

payload = dict(problem_id="examining-metastatic-behavior-within-6sciadvabb3308", tool="SymPy", checks=checks,
               source_sha256="05f790d418b76011ebfd6ca3607acffc9335aa6ec1232ad7983d2db8c0abacb8", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
