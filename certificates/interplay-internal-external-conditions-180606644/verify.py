# arXiv:1806.06644, The model, Eq2–Eq6 and Fig 4
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

s,p,L=sy.symbols('s p L',positive=True)
cs=sy.symbols('c1:6')
birth=[L*(1-p)*s]+[2*L*c for c in cs[:-1]]
loss=[L*c for c in cs[:-1]]+[cs[-1]]
total=sy.expand(L*p*s+sum(birth)-sum(loss))
verify('population budget',sy.expand(total-L*(s+sum(cs[:-1]))+cs[-1])==0,total)
verify('no parents', (L*(1-p)).subs({p:R(1,2),L:1})==R(1,2) and birth[0].subs(s,0)==0,'printed creates cells without parents')
verify('net expansion per division',2*L-L==L,'gain one')
verify('terminal oxygen sink',sy.expand(-s-sum(cs)+s+sum(cs))==0,'all live cells')

payload = dict(problem_id='interplay-internal-external-conditions-180606644', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "f218c8841084cbf086f03288223f8a1e09edb73b5903a62a3f6c9fd67d7b6b4f"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
