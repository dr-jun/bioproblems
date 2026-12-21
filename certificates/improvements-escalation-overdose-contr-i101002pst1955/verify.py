# PMC8932137, Design methods 1, 2, 5 and 6, discussion of uniform support
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

g,a=sy.symbols('g a',positive=True)
w=g**4
M=sy.integrate(w,(g,0,1)); F=sy.integrate(w,(g,0,a))/M
verify('example posterior',F==a**5 and F.subs(a,1)==1,F)
verify('mean strictly internal',sy.integrate(g*w,(g,0,1))/M==R(5,6),R(5,6))
verify('nearest versus floor on grid 0 1',R(5,6)>R(1,2) and R(5,6)<1,'rounding matters')
p,q,r,s=sy.symbols('p q r s',positive=True)
verify('reweight threshold',sy.cancel(p*r/((p*r)+(q*s))-p/(p+q)-p*q*(r-s)/((p+q)*(p*r+q*s)))==0,'sign of r-s')

payload = dict(problem_id='improvements-escalation-overdose-contr-i101002pst1955', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "75ecbda5394b81aa72920b35d7f961ce8ee8d7d0d9b612a9062e83016187a07b"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
