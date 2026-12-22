"""Independent mathematical checks. PMC6522071, Eqs. (0.1)–(0.7), Algorithm 1 and Theorem 1."""
import hashlib
import json
from pathlib import Path
import sympy as s
from sympy import Rational as Q

checks = []
def check(label, condition):
    if not bool(condition):
        raise ArithmeticError(label)
    checks.append(dict(name=label, ok=True))

def same(label, lhs, rhs):
    check(label, s.simplify(lhs-rhs) == 0)

from itertools import combinations
X=s.Matrix([10,1,1]);y=s.Matrix([10,0,0])
b=(X.T*X).inv()*X.T*y
same('contaminated estimate',b[0],Q(50,51))
r=y-X*b
same('leverage masks gross error',abs(r[0]),Q(10,51))
same('median absolute residual',sorted(map(abs,r))[1],Q(50,51))
same('missed at k two',sum(int(bool(abs(v)>2*Q(50,51))) for v in r),0)
for j in range(3):
    keep=[i for i in range(3) if i!=j]
    xx=X[keep,:];yy=y[keep,:]
    loss=(yy-xx*(xx.T*xx).inv()*xx.T*yy).norm()**2
    same('trimmed loss '+str(j),loss,0 if j==0 else Q(100,101))
Z=s.Matrix([[1,0],[1,1],[0,1],[2,3]])
check('every pair independent',all(Z[list(a),:].det()!=0 for a in combinations(range(4),2)))
for a,h in [(Q(1,4),2),(Q(1,3),2),(Q(3,4),Q(3,2))]:
    j=next(i for i in range(1,9) if a*h**i>=1)
    check('stopping boundary '+str(a),a*h**(j-1)<1<=a*h**j)

report = dict(problem_id="fast-robust-deconvolution-tumor-nalpcbi1006976", tool="sympy-"+s.__version__, verified=True,
              source_sha256="a67fd8e1d8f2c1663c16534006b603cb4f3f2adff4b0d10bdc5d61b4644851a3", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
