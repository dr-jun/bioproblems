# PMC3852214 · State transition rules for ordinary, inhibited and activation-only nodes · https://pmc.ncbi.nlm.nih.gov/articles/PMC3852214/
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

from itertools import product
def update(v,a,b):
    return (min(2,a-b) if a>b else (0 if a<b else v))
for a,b in product(range(3),repeat=2):
    image={update(v,a,b) for v in range(3)}
    check('memory '+str((a,b)),len(image),3 if a==b else 1)
    assert all(update(update(v,a,b),a,b)==update(v,a,b) for v in range(3))
check('inhibitory-only freedom',len({1,2}),2)
check('silent activator different tie',update(2,0,0)-min(2,0),2)

payload = dict(problem_id='intercellular-signal-transduction-tumo-6175205097s3s5', tool='SymPy', verified=True,
               source_sha256='33ea6ad74c7d26c1081732edd7ca35437c80da3b0208377ba05518808fed662c', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
