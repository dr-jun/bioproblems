# PMC13532064 · Boolean logic model, gene assignment, Table 1 and Fig. 2A · https://pmc.ncbi.nlm.nih.gov/articles/PMC13532064/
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

from itertools import product,combinations
rules=list(product((0,1),repeat=4))
def template(x):return tuple(x[j]-x[i] for i,j in combinations(range(4),2))
modes={template(x) for x in rules}
check('all templates',len(modes),15)
check('nonconstant',len(modes-{(0,)*6}),14)
check('constant degeneracy',sum(not any(template(x)) for x in rules),2)
for k in range(1,4):
    check('squared norm '+str(k),sum(v*v for v in template([1]*k+[0]*(4-k))),k*(4-k))
check('minimum squared separation',min(sum((a-b)**2 for a,b in zip(u,v)) for u,v in combinations(modes-{(0,)*6},2)),3)
check('B4 minus B15 squared',sum((a-b)**2 for a,b in zip(template([0,1,0,1]),template([1,1,1,0]))),11)

payload = dict(problem_id='deciphering-mechanisms-statin-ezetimib-01002psp470329', tool='SymPy', verified=True,
               source_sha256='60a9a7ada9c39af29a6555f4bb961cbbda1f566f371cb37b29d7565785ece5d8', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
