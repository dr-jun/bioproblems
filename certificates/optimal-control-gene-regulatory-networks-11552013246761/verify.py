# PMC3763581 · Problem 1, Example 4 and 8, Eqs. (10)–(12), (30)–(43) · https://pmc.ncbi.nlm.nih.gov/articles/PMC3763581/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

from itertools import product
def words(n):
    if n<=0: return {()}
    return {(token+xs)[:n] for token in [(0,0),(1,1,0)] for xs in words(n-len(token))}
U=words(5)
check('admissible schedule count',len(U),5)
check('spurious schedule',int((1,1,0,0,1) in U))
check('recovery permits zero at step five',int((0,0,1,1,0,0) in words(6)),1)
def fw(x):
    a,b,c,d,e,f,g=x
    return (1-f,(1-b)*(d|f),1-g,d,b|(1-g),c|d,(1-b)|g)
def path(u,modes):
    x=(1,0,1,0,1,0,0)
    cost=0
    prob=1
    for action,mode in zip(u,modes):
        cost+=x[0]
        prob*=((8,2),(1,9))[action][mode]
        if not mode: x=fw(x)
    return cost+10*x[0],R(prob,10**5)
for rho,target,opt,bound in [(R(1,10**5),2,(0,)*5,15),(R(1,5),2,(0,0,1,1,0),2)]:
    C={u:[v for m in product(range(2),repeat=5) for v,p in [path(u,m)] if p>=rho] for u in U}
    check('minimum '+str(rho),min(v for a in C.values() for v in a),target)
    check('specific minimum '+str(rho),min(C[opt]),target)
    check('specific maximum '+str(rho),max(C[opt]),bound)
    check('unconditional mass '+str(rho),sum(path(opt,m)[1] for m in product(range(2),repeat=5)),1)
check('printed schedule cost',min(C[(1,1,0,0,0)]),4)
check('corrected schedule probability',path((0,0,1,1,0),(0,0,1,1,0))[1],R(1296,3125))
check('all five optima per word',sum(min(c) for c in C.values()),47)
check('unavoidable initial costs',fw((1,0,1,0,1,0,0))[0],1)

payload = dict(problem_id='optimal-control-gene-regulatory-networks-11552013246761', tool='SymPy', verified=True,
               source_sha256='69001c81d160f44bc3bf65f857cd719fd49cb6059674cc47cdd72826e1227d6e', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
