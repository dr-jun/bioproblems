# PMC13815126 · Methods (Dosing definitions, Cost calculation), Tables 1–4 and supplementary vial comparison · https://pmc.ncbi.nlm.nih.gov/articles/PMC13815126/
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

p,w,k,e=s.symbols('p w k e',positive=True)
for fixed,rate in zip([80,240,360,480],[1,3,R(9,2),6]):
    check('break-even '+str(fixed),fixed/rate if rate==R(9,2) else R(fixed,rate),80)
    check('individual '+str(fixed),p*fixed-p*rate*w,p*rate*(80-w))
check('inclusion flow',17161-13474-2-372-70,3243)
check('patients',2434+809,3243)
check('majority',2*1622-3243,1)
check('weight robustness',80-R(110,100)*R(5965,100),R(2877,200))
check('difference of separate medians',311443-251750,59693)
check('paired discrepancy',89540-(311443-251750),29847)
check('vial reduction',89540-72394,17146)
check('rounding of average difference',369000-277520-91481,-1)
for i,y in enumerate([115494,102517,89540,76563,63586]):
    check('weight sensitivity '+str(i),y,89540+(2-i)*12977)

payload = dict(problem_id='estimated-acquisition-cost-differences-40801026005826', tool='SymPy', verified=True,
               source_sha256='be556f85c5a552bd48a3d8c6e31f4dcc158e2ace8ba6c194bbdd9040fe325a89', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
