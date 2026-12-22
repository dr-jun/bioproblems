"""Independent mathematical checks. PMC12055957, Eqs. (8)–(13), constriction and cross-slot."""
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

V,U,a,b,c,r=s.symbols('V U a b c r',positive=True)
same('Ca invariance',r*V*U/(r*b),V*U/b)
same('surface invariance',r*c/(r*V*a),c/(V*a))
same('viscosity ratio',r*b/(r*V),b/V)
same('axis inverse',(1+(a-b)/(a+b))/(1-(a-b)/(a+b)),a/b)
same('scale free DI',1-2*s.sqrt(s.pi*a*r**2)/(r*c),1-2*s.sqrt(s.pi*a)/c)
R=[(-1,0),(1,0)]
S=R+[(0,1),(0,-1)]
def mean(A,B):
    return sum(min(s.sqrt((x-u)**2+(y-v)**2) for u,v in B) for x,y in A)/len(A)
for A in [R,S]:
    check('center '+str(len(A)),sum(x for x,y in A)==sum(y for x,y in A)==0)
same('directed loss',mean(R,S),0)
same('reverse',mean(S,R),s.sqrt(2)/2)
same('symmetric loss',max(mean(R,S),mean(S,R)),s.sqrt(2)/2)

report = dict(problem_id="transient-flow-induced-deformation-10237024019209", tool="sympy-"+s.__version__, verified=True,
              source_sha256="6e545c6a65746e3c4bef351eff177c3a52ce9b9ba01d8f563fa6b860be6d8464", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
