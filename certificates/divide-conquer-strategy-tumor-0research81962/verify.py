# PMC4830216 · Modeling approach Eq. 1, Figs. 2–3, Results and discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC4830216/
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

from itertools import combinations
N,n,Q=s.symbols('N n Q',integer=True,positive=True)
check('falling ratio',s.combsimp(s.binomial(N-n,Q)/s.binomial(N,Q)),s.factorial(N-n)*s.factorial(N-Q)/(s.factorial(N-n-Q)*s.factorial(N)))
check('center prevalence crosses',R(17,19**2),R(17,361))
check('DAC one-site',R(17,27**2),R(17,729))
for L,d in [(5,1),(27,4)]:
 centers=[(i,j) for i in range(d,L-d) for j in range(d,L-d)]
 hit=lambda x,y:sum((x==i and abs(y-j)<=d) or (y==j and abs(x-i)<=d) for i,j in centers)
 check('central incidence '+str(L),hit(L//2,L//2),4*d+1)
 check('corner incidence '+str(L),hit(0,0),0)
 check('cross incidence sum '+str(L),sum(hit(i,j) for i in range(L) for j in range(L)),(L-2*d)**2*(4*d+1))
check('two subtypes',1-2*s.binomial(7,3)/s.binomial(9,3)+s.binomial(5,3)/s.binomial(9,3),R(sum(bool(set(v)&{0,1}) and bool(set(v)&{2,3}) for v in combinations(range(9),3)),84))

payload = dict(problem_id='divide-conquer-strategy-tumor-0research81962', tool='SymPy', verified=True,
               source_sha256='bee30fbdb13bc13121ea37a7be43c6a583f55c79cac7ff4c74e8a061717055a3', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
