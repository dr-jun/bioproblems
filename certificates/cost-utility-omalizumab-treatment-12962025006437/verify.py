# PMC12285021 · UAS7 Markov model, economic evaluation, Table 3, Figs 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12285021/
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

def asint(x):
    return int(bool(x))

inc=R('56053.51')-R('30850.87')
check('literal cost gap',inc,R('25202.64'))
check('literal ICER',inc/R('.16'),157516+R(1,2))
a,b=R('56053.514'),R('30850.866')
diff=(a-b)/R('160411.52')
for label,raw,rounded in [('A',a,'56053.51'),('B',b,'30850.87'),('increment',a-b,'25202.65'),('effect',diff,'.16'),('total',diff+R('6.06'),'6.22')]:
    check(label+' joint witness',asint(abs(raw-R(rounded))<R('.005')),1)
for i in range(1,4):
    check('threshold robust '+str(i),asint(i*85698*R('.155')>R('25202.655')),asint(i>=2))
check('below threshold',asint(85698*R('.165')<R('25202.645')),1)
check('one-way change at upper threshold',asint(R('160411.52')*R('1.125')<257094),1)

payload = dict(problem_id='cost-utility-omalizumab-treatment-12962025006437', tool='SymPy', verified=True,
               source_sha256='978681de645cf81a2618bed097b10fa7b336e5ff9f1dcdcc40404ebfa9251e2f', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
