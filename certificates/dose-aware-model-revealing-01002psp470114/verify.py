# PMC12706421 · Fig. 2, meaningful partitions, Eqs. (1)–(7) · https://pmc.ncbi.nlm.nih.gov/articles/PMC12706421/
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

from itertools import combinations_with_replacement as comb
F=(1<<25)-1
I=[sum(((1<<h)-1)<<(5*j) for j,h in enumerate(reversed(t))) for t in comb(range(6),5)]
def adjacent(x,diagonal):
    a=x&-x
    l=F//31
    while True:
        b=a|((a&~l)>>1)|((a&~(l<<4))<<1)
        v=b if diagonal else a
        b=(b|(v>>5)|(v<<5))&x
        if a==b:return a==x
        a=b
def enumerate_groups(diag):
    edges={x:[y for y in I if not x&~y and (y^x).bit_count()>=4 and adjacent(y^x,diag)] for x in I}
    def rec(x,path):
        for y in edges[x]:
            q=path+[y^x]
            if y==F and len(q)>=3:
                bins[len(q)].append(tuple(q))
            if y!=F and len(q)<5:rec(y,q)
    bins=[[] for _ in range(6)]
    for x in I:
        if 1<=x.bit_count()<=10:rec(x,[x])
    return bins[3:]
def tr(x):return sum(1<<(5*(i%5)+i//5) for i in range(25) if x>>i&1)
check('ideals',len(I),s.binomial(10,5))
for L,raw,pairs,published,unique in zip(enumerate_groups(False),[5775,39248,55194],[0,13,69],[5775,39235,55125],[5775,39085,53025],strict=True):
    label='K='+str(len(L[0]))
    T={x:tr(x) for l in L for x in l}
    matches=[l for l in L if {T[x] for x in l}==set(l) and not all(T[x]==x for x in l)]
    assert all(tuple(T[x] for x in l) in set(matches) for l in matches)
    check(label+' ordered chains',len(L),raw)
    check(label+' transpose pairs',len(matches),2*pairs)
    check(label+' after pairing',len(L)-len(matches)//2,published)
    check(label+' distinct groupings',len(set(tuple(sorted(l)) for l in L)),unique)
    assert len(set(L))==len(L)
u,v,z=s.symbols('success failure prob',positive=True)
ell=u*s.log(z)+v*s.log(1-z)
check('pooled score',ell.diff(z)*z*(1-z),u-(u+v)*z)
check('unique interior MLE',ell.diff(z).subs(z,u/(u+v)))
check('curvature',ell.diff(z,2),-u/z**2-v/(1-z)**2)

payload = dict(problem_id='dose-aware-model-revealing-01002psp470114', tool='SymPy', verified=True,
               source_sha256='69b234af62ff5bfca35dc5f4f71e324515cd23ea7c1996c3e3804dd049161899', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
