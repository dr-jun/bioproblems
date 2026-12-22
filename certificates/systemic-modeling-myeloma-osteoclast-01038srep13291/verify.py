# PMC4539608 · Model optimization, Eqs. (1)–(3) and interaction graphs · https://pmc.ncbi.nlm.nih.gov/articles/PMC4539608/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

import itertools
for m in range(6):
 for z in itertools.product([0,1],repeat=m):
  Y=[y for y in (0,1) if all(t>=y for t in z) and 1-y<=sum(1-t for t in z)]
  assert Y==[int(all(z))]
check('patterns through five',sum(2**m for m in range(6)),63)
for n in (45,42):
 check('robust gap '+str(n),1-R(n,46),R(46-n,46))
 check('endpoint tie '+str(n),1-R(1,n)*n)
 check('beyond endpoint '+str(n),1-R(2,n)*n,-1)
for pred,counts in [((-1,1),(1,4)),((0,0),(2,2))]:
 check(str(pred)+' Hamming',sum(t!=1 for t in pred),counts[0])
 check(str(pred)+' squares',sum((t-1)**2 for t in pred),counts[1])

payload = dict(problem_id='systemic-modeling-myeloma-osteoclast-01038srep13291', tool='SymPy', verified=True,
               source_sha256='b87ac4c69748ed194cba3032fa7db2c36e3822e7c139505bce9a68ce6cdbe393', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
