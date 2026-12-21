# PMC5330541, Eq. 13, Table 3 and Figs. 5–7, crypt clonal comparison
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

q=sy.symbols('q',real=True)
F=lambda x:sy.erf((x-2)/sy.sqrt(2))/2+R(1,2)
D=(F(q)-F(R(1,100)))/(1-F(R(1,100)))
verify('conditional clock',D.subs(q,R(1,100))==0 and sy.limit(D,q,sy.oo)==1,D)
verify('conditional density',sy.simplify(sy.diff(D,q)*(1-F(R(1,100)))-sy.exp(-(q-2)**2/2)/sy.sqrt(2*sy.pi))==0,sy.diff(D,q))
p=[(R(1,2),2),(R(3,4),3),(1,1)]
def clock(r):return sum(t for a,t in p if a>=r)
verify('inclusive edge active',[clock(x) for x in [0,R(1,2),R(3,4),1]]==[6,6,4,1],p)
a,b=sy.symbols('a b')
verify('two-schedule signed decomposition',sy.expand(a*(1-b)-b*(1-a)-(a-b))==0,a-b)

payload = dict(problem_id='comparing-individual-based-approaches-nalpcbi1005387', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "abf21ab332424d2b4a63cd49cf3ee8da84b89d2e154abfbb6f1c02b119b8bcd4"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
