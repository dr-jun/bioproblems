# PMC8246729, Methods R definition and CKD criterion, Tables 1–2, Fig 2
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

# Tables 1 and 2: displayed data in hundredths, test thresholds on recomputed ratios.
for j,(a,b,c) in enumerate([(241,236,102),(384,320,120),(190,308,62),(158,145,109),(329,455,72),(188,183,97),(322,500,64),(279,240,116)]):
    r=R(a,b)
    lo,hi=R(2*a-1,2*b+1),R(2*a+1,2*b-1)
    mismatch=hi<R(2*c-1,200) or lo>R(2*c+1,200)
    verify('Table 1 rounding '+str(j+1),mismatch==(j==5),(r,lo,hi,mismatch))
rows=[(144,81,247,111),(93,81,158,111),(158,78,240,92),(90,78,136,92),(85,136,105,136),(128,136,159,136),(84,136,104,136),(128,136,159,136),(137,272,172,272),(255,272,318,272),(108,272,135,272),(172,272,214,272),(220,272,275,272),(243,272,303,272)]
for i,(a,b,c,d) in enumerate(rows):
    r,u=R(a,b),R(c,d)
    verify('joint CKD criterion '+str(i+1), (R(4,5)<=r<=R(6,5) and R(4,5)<=u<=R(6,5))==(i in (5,7,9,12,13)),(r,u))
verify('dual substrate reciprocal',R(188,183)>1>R(97,100) and abs(R(183,188)-R(97,100))<R(1,200),'inverse direction compatible')

payload = dict(problem_id='use-physiologically-based-pharmacokine-i101002cpt1205', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "f35936e895a8119ed564f7ad6e0bbc04ec7344c8913238704e10bcbd77d37281"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
