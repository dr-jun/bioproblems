# 2503.13925 · Partition counts preceding Fig quartet_prop and Empirical vs. Theoretical Results · https://arxiv.org/src/2503.13925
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
from collections import Counter
k=s.Symbol('k')
p=[1,4*(k-1),3*(k-1),6*(k-1)*(k-2),(k-1)*(k-2)*(k-3)]
check("partition",sum(p),k**3)
for n in range(2,9):
    c=Counter(tuple(sorted(Counter(z).values())) for z in product(range(n),repeat=4))
    for t,v in zip([(4,),(1,3),(2,2),(1,1,2),(1,1,1,1)],p):
        check(f'{n} groups {t}', c[t],n*s.sympify(v).subs(k,n))
check("strict gap above four",s.expand(45*(k+5)**3-64*(p[2]+p[3]).subs('k',k+5)),45*k**3+291*k**2+495*k+249)

payload = dict(problem_id='reconstructing-lineage-trees-phenotypi-250313925', tool='SymPy', verified=True,
               source_sha256='ab9b29a95c070d7989a3f664e2947a989e1bd95b157f34ae96510abb89ad73b9', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
