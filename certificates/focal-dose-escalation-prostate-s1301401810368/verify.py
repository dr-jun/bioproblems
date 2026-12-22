# PMC5930745 · Generation of contours, IMRT planning, Results Fig. 2, Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC5930745/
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

for x in range(8):
    a,b,h=map(int,format(x,'03b'))
    check('histology coverage union '+str(x),h*(a|b),h*a+h*b-h*a*b)
check('overlap of two expanded regions',86+74-93,67)
check('PET only',93-74,19)
check('MRI only',93-86,7)
check('outside',100-93,7)
for d,n,v in [(95,35,R(760,7)),(80,38,R(1552,19))]:
    check('EQD2 at alpha/beta 3, '+str(d),d*(R(d,n)+3)/5,v)

payload = dict(problem_id='focal-dose-escalation-prostate-s1301401810368', tool='SymPy', verified=True,
               source_sha256='bb1535df9876c1ac7cec368b6310a1c71040e5ff5dd29c31f761dd176468f12b', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
