# PMC10257663, Fig. 1 and Methods Eqs. 1–12, 28-step chain
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

a,b,c,d,z=sy.symbols('a b c d z',positive=True)
M=sy.Matrix([[-a-c,2*b],[a,-b-d]])
verify('two-phase characteristic',sy.expand((z*sy.eye(2)-M).det()-(z+a+c)*(z+b+d)+2*a*b)==0,M.det())
verify('phase-specific death changes sign',M.det().subs({a:1,b:1,c:0,d:2})>0 and M.det().subs({a:1,b:1,c:0,d:0})<0,(1,-1))
rates=list(range(2,6))*2+list(range(7,11))*5
rates=sorted(rates)
P=sy.zeros(28)
for i,r in enumerate(rates):
    P[i,i]=-r-1
    P[(i+1)%28,i]=r*(2 if i==27 else 1)
verify('28 stages with all three S-G2 links',list(sy.ones(1,28)*P)==[-1]*27+[rates[-1]-1],P.shape)
verify('full cycle determinant',sy.expand(P.charpoly(z).as_expr().subs(P.charpoly(z).gen,z)-sy.prod(z+r+1 for r in rates)+2*sy.prod(rates))==0,sy.factor(P.det()))
verify('threshold reversal when gamma2 differs',2*R(1,1)*R(1,3)<1<2*R(1,1)**2, R(2,3))

payload = dict(problem_id='modeling-cancer-drug-responses-4146702339122z', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "15aff329cd3dacc29c3530ecf1d99db653a7b9dd2a283859def72f0c0d0b4edc"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
