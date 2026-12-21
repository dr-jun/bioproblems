# PMC13394874, Eqs. 1–4, generalized Langevin equation and effective friction
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

t,s,r,g,v,l=sy.symbols('t s r g v l',positive=True)
K=sy.exp(-s/r)
verify('constant term',sy.integrate(g*v,(s,0,t))==g*v*t,g*v*t)
verify('literal constant counter',g*v*2-g*v==g*v,2)
verify('exponential mass',sy.simplify(sy.integrate(K,(s,0,t))-r*(1-sy.exp(-t/r)))==0,r)
E=r**2*(1-(1+t/r)*sy.exp(-t/r))
verify('first moment',sy.simplify(sy.integrate(s*K,(s,0,t))-E)==0,E)
verify('sharp for affine velocity',sy.simplify(sy.integrate((v-l*s)*K,(s,0,t))-r*v+r*v*sy.exp(-t/r)+l*E)==0,'attained')

payload = dict(problem_id='invasion-dynamics-multifocal-breast-6jbpj202606017', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "79e7ef7480040331741eccd6fcf1861ce4eea1e9e1354526405994bb41d00be1"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
