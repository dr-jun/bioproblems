# PMC10880349 · Base-case analysis, Table 3, Fig. 3, supplementary PSA · https://pmc.ncbi.nlm.nih.gov/articles/PMC10880349/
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

for j,(c,y,q,r) in enumerate([(1498905,5779,3789,3955938),(1741333,17099,9223,1888033)]):
    check('worst margin '+str(j),int(1000*(c-1)>150000*(q+1)),1)
    check('ICUR consistent with displayed gains '+str(j),int(bool(abs(R(10000*c,r)-q)<1)),1)
    check('survival versus quality '+str(j),int(y>q),1)
    check('life-year outcome under upper WTP '+str(j),int(1000*c<150000*y),j)
    check('minimum saving, tenths '+str(j),c-150*q,[930555,357883][j])
check('conditional PSA difference',R(84,100)-R(95,1000),R(149,200))

payload = dict(problem_id='economic-evaluation-cemiplimab-plus-12885024119926', tool='SymPy', verified=True,
               source_sha256='e1c51d66bf64844dd602e408cf19ca9249d28d240799dbac595265de5db66b52', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
