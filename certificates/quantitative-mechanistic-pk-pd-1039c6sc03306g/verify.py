# PMC5417014, Eqs. 1–4, Modeling target occupancy and efficacy
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

t,k,h,d,y,n,b,x=sy.symbols('t k h d y n b x',positive=True)
r=k*b**n/(b**n+x**n)-d
u=y*sy.exp(t*r)
verify('constant occupancy interval',sy.simplify(sy.diff(u,t)-r*u)==0,u)
verify('occupancy slope',sy.simplify(sy.diff(r,x)+k*n*b**n*x**(n-1)/(b**n+x**n)**2)==0,sy.diff(r,x))
verify('threshold',sy.cancel((k*b**n-d*(b**n+h)).subs(h,b**n*(k/d-1)))==0,'x^n=b^n(k/d-1)')
z=sy.exp(-k*x*t/(b+x))
verify('irreversible rate',sy.simplify(sy.diff(1-z,t)-k*x*z/(b+x))==0,1-z)

payload = dict(problem_id='quantitative-mechanistic-pk-pd-1039c6sc03306g', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "8b3d228db0a2b3f85b14ce83d42539e4df9f4bcfc7d353e02115cb66ffb3fb89"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
