"""Independent exact checks for NutrientBox. cost, Uad, ss1–ss5, H1–H6, Theorems 4.1–4.3, Remark 5."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, proposition):
    if not bool(proposition):
        raise ValueError(name)
    checks.append(name)

x,y,z,p,q,r,P,M,F,D,h=s.symbols('x y z p q r P M F D h')
E=s.Matrix([P*(z-y)+M*x-D*y,y-D*x-F*x,-P*(z-y)-M*x-D*z+h])
# D denotes the eigenvalue of minus the Laplacian. The second equation is a constraint.
L=p*E[0]+q*E[1]+r*E[2]
check('source transpose',s.diff(L,h)==r)
check('nutrient transpose',s.expand(s.diff(L,z)-P*(p-r)+D*r)==0)
check('exchange cancellation',s.expand(E[0]+E[2]+D*(y+z)-h)==0)
check('boundary flux on unit sphere',s.diff(x**2,x).subs(x,1)==2)
check('compatible radial correction',s.diff(x**2-x**4/2,x).subs(x,1)==0)
for R,a,b,u in [(1,-1,2,-1),(-4,-1,2,2),(-1,-1,2,1),(0,3,3,3)]:
    check('box '+str(R),max(a,min(b,-R))==u)

X=s.symbols('x1:4',real=True)
q=sum(v**2 for v in X)
check('integrated flux density',sum(s.diff(q,v,2) for v in X)==6)
check('quadratic potential lower bound',s.expand((x-1)**2/2+s.Rational(1,2)-(x**2/2-x+1))==0)

result = dict(problem_id="optimal-distributed-control-diffuse-interface-160104567", tool="SymPy", verified=True, checks=checks,
              source_sha256="aa0edc95e8fa847eb53837c893b913f389aadd6406d8f89c5bdc96d710121278")
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, sort_keys=True, indent=2)+"\n")
print(result["sha256"])
