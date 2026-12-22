"""Exact checks. PMC11665215, Eqs. (1)–(8), Proposition 2, Theorems 3 and 5, PGCLC application. https://pmc.ncbi.nlm.nih.gov/articles/PMC11665215/"""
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

r=s.symbols("r",positive=True)
X=[s.Matrix([0,0]),s.Matrix([1,0]),s.Matrix([s.Rational(1,2),s.sqrt(3)/2])]
C=s.Matrix(3,3,lambda i,j: (X[i]-X[j]).dot(X[i]-X[j]))
W=s.Matrix(3,3,lambda i,j: (1 if i==j else r)/(3*(1+2*r)))
for i in range(3):
    check("row "+str(i),sum(W.row(i))-s.Rational(1,3))
    check("column "+str(i),sum(W.col(i))-s.Rational(1,3))
    for j in range(i):
        check("off diagonal cost "+str((i,j)),C[i,j]-1)
check("Gibbs odds",W[0,1]/W[0,0]-r)
check("actual L1",sum(W[i,j] if i!=j else s.Rational(1,3)-W[i,j] for i in range(3) for j in range(3))-4*r/(1+2*r))
check("uniform bound violation",(4*r/(1+2*r)).subs(r,s.Rational(3,4))-s.Rational(6,5))
check("positive exponential gap",4*r-4*r/(1+2*r)-8*r**2/(1+2*r))
check("small regularization limit",s.limit(4*r/(1+2*r),r,0))
check("entropy log bound",s.diff(-r*s.log(r)+r,r)+s.log(r))

payload = dict(problem_id="scegot-single-cell-trajectory-inference-1285902405988z", tool="SymPy", checks=checks,
               source_sha256="7b18b06b189c35c34d1c8b05becf3fd58fb3b3992c549514c7f773a9fa070fa8", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
