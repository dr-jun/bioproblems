# PMC4687979, protein steady-state equation after Eq. 5 and zero Neumann boundary
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

a,b,d,v=sy.symbols('a b d v',positive=True)
p=(a-b)/(a+d)
q=a/(a+b+d)
verify('constant extraction residual',sy.cancel(a*(1-p)-b-d*p)==0,p)
verify('negative printed state',p.subs({a:1,b:2,d:1})==-R(1,2),-R(1,2))
verify('proportional extraction residual',sy.cancel(a*(1-q)-b*q-d*q)==0,q)
verify('uptake elasticity',sy.cancel(sy.diff(b*q,b)-a*(a+d)/(a+b+d)**2)==0,sy.diff(b*q,b).factor())

payload = dict(problem_id='simulation-protein-shedding-kinetics-04137cins35374', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "7b07c779c1cb48489babf47dd7c88a9bf2dbcf990c66c736abe2306cdc5fd872"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
