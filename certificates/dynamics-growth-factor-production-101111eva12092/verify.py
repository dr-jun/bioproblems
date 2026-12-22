# PMC3901545 · Public goods game, spatial updates, gradient of selection, Figs. 1–10 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3901545/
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

from math import comb
x=s.Symbol('x')
def logistic(n):
    V=[1/(1+s.Integer(2)**(n-2*j)) for j in range(n+1)]
    return [s.cancel((v-V[0])/(V[-1]-V[0])) for v in V]
b=logistic(3)
G=sum(comb(2,j)*x**j*(1-x)**(2-j)*(b[j+1]-b[j]-R(19,56)) for j in range(3))
check('gradient',G,R(2,7)*(x-R(1,4))*(R(3,4)-x))
check('unstable crossing',s.diff(G,x).subs(x,R(1,4)),R(1,7))
check('stable crossing',s.diff(G,x).subs(x,R(3,4)),-R(1,7))
def count(Z,i,n,j,printed):
    return comb(i,j)*comb(Z-1-(j if printed else i),n-1-j) if j<=i else 0
for Z in range(2,15):
    for i in range(1,Z):
        for n in range(1,Z+1):
            assert sum(count(Z,i,n,j,False) for j in range(n))==comb(Z-1,n-1)
bad=[count(4,2,3,j,True) for j in range(3)]
good=[count(4,2,3,j,False) for j in range(3)]
check('printed mass',R(sum(bad),3),R(8,3))
check('consumer payoff bias',sum((a-c)*v for a,c,v in zip(bad,good,b))/3,R(4,21))
b=logistic(5)
cost=b[4]-b[1]
assert 0<cost<1
def type_at(i,j):
    return int(i%30<15)
def score(i,j):
    return b[sum(type_at(i+a,j+c) for a,c in [(0,0),(1,0),(-1,0),(0,1),(0,-1)])]-cost*type_at(i,j)
edges=[score(i,j)-score(i+a,j+c) for i in range(30) for j in range(30) for a,c in [(1,0),(0,1)] if type_at(i,j)!=type_at(i+a,j+c)]
check('heterotypic edges',len(edges),60)
check('all edge ties',sum(q*q for q in edges))
check('stripe cost',cost,R(77,93))

payload = dict(problem_id='dynamics-growth-factor-production-101111eva12092', tool='SymPy', verified=True,
               source_sha256='a4c1f1bf7003d9f88a419310d6f311e7a6172dee48902a77d16da70aacd6ecb9', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
