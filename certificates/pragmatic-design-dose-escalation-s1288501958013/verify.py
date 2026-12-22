# PMC6595589 · The STARPAC design and rules, Fig. 1, Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6595589/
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

import itertools
a,b,t=s.symbols('a b target')
check('squared distance switch',(a-t)**2-(b-t)**2,(b-a)*(2*t-a-b))
check('last neighboring prior pair midpoint',R(25+30,200),R(11,40))
check('border tie below and above', (R(25,100)-R(3,10))**2,(R(35,100)-R(3,10))**2)
for n in range(1,6):
    ways=[z for z in itertools.product(range(6),repeat=n) if sum(z)==24]
    check(f'no six yet after 24 with {n} levels',len(ways),5 if n==5 else 0)
check('prior no toxicity through three steps',R(85,100)*R(80,100)*R(75,100),R(51,100))

payload = dict(problem_id='pragmatic-design-dose-escalation-s1288501958013', tool='SymPy', verified=True,
               source_sha256='eb18e7b36a1e114b31b023dcbcd8a167cc66bd03d5c880fc21bd14f691210be1', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
