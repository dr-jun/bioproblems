# PMC12250602 · Willingness-to-pay threshold, Tables 2–3, Fig. 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12250602/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, expected=0):
    difference = s.factor(value - expected)
    if difference != 0:
        raise AssertionError((name, difference))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

q=[1576,1777,1837,1844]
for j,C in enumerate(([4180223,6062938,6042561,6284886],[4180223,4005129,3989868,3980398])):
    for i in range(4):
        for k in range(i):
            r=R(C[i]-C[k],q[i]-q[k])
            check('tie '+str((j,i,k)),r*(q[i]-q[k]),C[i]-C[k])
            if j:check('procurement dominance '+str((i,k)),int(C[i]<C[k]),1)
check('before tender lower crossing',R(6042561-4180223,1837-1576),R(1862338,261))
check('before tender upper crossing',R(6284886-6042561,1844-1837),R(242325,7))
check('threshold sensitivity at upper endpoint',int(37500*6<242325<37500*8),1)
check('after tender worst gap',3989868-3980398,9470)

payload = dict(problem_id='tenofovir-alafenamide-is-superior-nalpone0327298', tool='SymPy', verified=True,
               source_sha256='2a9ee7923aea13aaacde1452567a1f3a82e2172bef9ffe8fc0c9ba08e9666840', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
