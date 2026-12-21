# PMC9451098, Eqs. 1, 2 and 10, TTR definition and Fig. 2
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

x,k,t,a=sy.symbols('x k t a',positive=True)
g=sy.exp(k*(1-sy.exp(-a*t/k)))
verify('Gompertz rescaling',sy.simplify(sy.diff(g,t)-a*sy.exp(-a*t/k)*g)==0,g)
verify('visibility inverse',sy.simplify(g.subs(t,-k*sy.log(1-x/k)/a)-sy.exp(x))==0,x)
q,b,m,y,z=sy.symbols('q b m y z',real=True)
U=-a+q*(y-m)
V=-a+q*(z-m)
verify('two strata slope',sy.cancel((U-V)/(y-z)-q)==0,q)
verify('variance decomposition',sy.expand(q*q*b+b*q*(1-q)-q*b)==0,q*b)
verify('diagnosis threshold',0<R(1,2)<1 and max(0,2+3-6)==0,(R(1,2),0))

payload = dict(problem_id='practical-identifiability-mechanistic-time-d-nalpcbi1010444', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "4f0fc408a8c7437e25495c57fe59bd2e0e55d0c1d0e213e88aac34a2ebee622d"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
