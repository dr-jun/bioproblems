# PMC11885588, population balance derivation and E, H, M subpopulation integrals
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

p,q,a,b,x,y,r,s=sy.symbols('p q a b x y r s',real=True)
A=sy.Matrix([[-a,b],[a,-b]])
u=sy.Matrix([p,q])
verify('redistribution',sum(A*u)==0,A*u)
m=p*x+(1-p)*y
V=p*(x-m)**2+(1-p)*(y-m)**2
verify('phenotype variance',sy.expand(V-p*(1-p)*(x-y)**2)==0,sy.factor(V))
dp=p*(1-p)*(r-s)-a*p+b*(1-p)
verify('variance generator',sy.simplify(sy.diff(V,p)*dp-(1-2*p)*(x-y)**2*dp)==0,dp)
verify('confounding transformation',sy.simplify(dp.subs({r:r+1,a:a+1-p})-dp)==0,'r+1,a+1-p')

payload = dict(problem_id='integrative-phenotype-structured-parti-41540025005024', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "5963f30d02084f5722d61830e6221b46edbd3242dd18ef0a9d2cfe6f1a1b4dd7"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
