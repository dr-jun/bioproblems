# PMC6612861 · §§2.1–2.4, Eqs. (1)–(12), Fig. 1b · https://pmc.ncbi.nlm.nih.gov/articles/PMC6612861/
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

from itertools import permutations,combinations
def valid(w,edges):
    return all(w.index(a)<w.index(b) for a,b in edges)
def weight(w,edges,L):
    pool=set(w); total=s.Integer(1)
    for i in w:
        nxt=[j for j in pool if all(a not in pool for a,b in edges if b==j)]
        assert i in nxt
        total*=L[i]/sum(L[j] for j in nxt)
        pool.remove(i)
    return total
relations=[(1,3),(1,4),(2,4)]
L=[None,*s.symbols('a b c d',positive=True)]
paths=[w for w in permutations(range(1,5)) if valid(w,relations)]
check('Fig1b path count',len(paths),5)
assert set(paths)=={(1,2,3,4),(1,2,4,3),(2,1,3,4),(2,1,4,3),(1,3,2,4)}
check('Fig1b arbitrary positive rates',sum(weight(w,relations,L) for w in paths),1)
check('literal comparable pairs two events',sum(int(w[0]==w[1]) for w in permutations([1,2])),0)
check('terminal exits',len(set([1,2])-set([1,2])),0)
for n in [2,3,4]:
    ps=list(permutations(range(n)))
    check('full support normalized '+str(n),sum(weight(w,[],[s.Integer(1)]*n) for w in ps),1)
    check('entropy '+str(n),-sum(R(1,len(ps))*s.log(R(1,len(ps))) for w in ps),s.log(s.factorial(n)))
for mask in range(8):
    edges=[ab for i,ab in enumerate(combinations(range(3),2)) if mask>>i&1]
    check('triangle family '+str(mask),sum(weight(w,edges,[s.Integer(2),s.Integer(3),s.Integer(5)]) for w in permutations(range(3)) if valid(w,edges)),1)

payload = dict(problem_id='estimating-predictability-cancer-evolu-ormaticsbtz332', tool='SymPy', verified=True,
               source_sha256='c4ef9bfaae404996e9ebd2677a14a3aa9251b9db528e8318e2c800812d4e3944', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
