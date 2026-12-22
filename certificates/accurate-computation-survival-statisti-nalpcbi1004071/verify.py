import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

from itertools import combinations, product
from collections import defaultdict, Counter
from math import comb
def direct(n,m,c):
    counts=Counter()
    for loc in combinations(range(n),m):
        v=S.Zero
        r=0
        for j in range(n):
            x=int(j in loc)
            v+=c[j]*(x-Rational(m-r,n-j))
            r+=x
        counts[v]+=1
    return {v:Rational(counts[v],comb(n,m)) for v in counts}
def forward(n,m,c):
    d={(0,S.Zero):S.One}
    for j in range(n):
        nxt=defaultdict(lambda:S.Zero)
        for (r,v),p in d.items():
            h=Rational(m-r,n-j)
            for x,w in enumerate((1-h,h)):
                if w:
                    nxt[r+x,v+c[j]*(x-h)]+=p*w
        d=nxt
    assert all(r==m for r,v in d)
    return {v:p for (r,v),p in d.items()}
for n in range(1,6):
    for m in range(n+1):
        for c in product((0,1),repeat=n):
            d=direct(n,m,c)
            assert sum(d.values())==1 and d==forward(n,m,c)
            for u in d:
                actual=sum(d[v] for v in d if abs(v)>=abs(u))
                tails=sum(d[v] for v in d if v<=-abs(u))+sum(d[v] for v in d if v>=abs(u))
                assert actual==tails-(d.get(0,0) if u==0 else 0)
    check("full permutation law and two-sided tails n="+str(n),True)
d=direct(3,1,[0,1,1])
check("zero at a censored first position",d=={0:S.One/3,S.Half:S.One/3,-S.Half:S.One/3})
check("boundary double counting",1+d[0]==Rational(4,3))
d=direct(3,1,[1,0,0])
check("asymmetry",d=={Rational(2,3):S.One/3,-S.One/3:Rational(2,3)})
e=symbols("e",positive=True)
check("Bernoulli error budget",expand((1-e/2)*(1+e)-1-e*(1-e)/2)==0)

result = dict(problem_id='accurate-computation-survival-statisti-nalpcbi1004071', tool="SymPy", source_sha256='68a5e410746cb6d92f5f66d7d083665c9f3390e47d354db0614efcbc0524e36f',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
