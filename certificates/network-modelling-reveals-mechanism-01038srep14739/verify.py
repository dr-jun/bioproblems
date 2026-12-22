# PMC4597205 · Fig. 3b, Boolean model and Supplementary Tables S5–S7
import json, hashlib
from pathlib import Path
import sympy as s

Q = s.Rational
checks = {}


def test(name, claim, value=True):
    if not claim or name in checks:
        raise ValueError(name)
    checks[name] = str(value)


def zero(name, expr):
    test(name, s.simplify(expr) == 0, 0)


import numpy as np
from collections import Counter
# Each row of supplementary Table S5 in the published order is a bit.
# All right sides use the old state. One state for each 21-bit assignment.
M=1<<21
states=np.arange(M,dtype=np.uint32)
(A,B,C,Y,G,F,I,L,J,K,U,Mf,D,N,P,H,T,O,S,R,Z)=[((states>>i)&1).astype(bool) for i in range(21)]
bits=[~T,~(H&G),F&~L,(B|S|U)&~G,~(R|A),C,A|R,~F,~O,R,K&~G,(F|N)&~L,
      (H&A)&~G,I,H&~G,(T|K)&~D,H&~(N|U),S,J,Mf,Y&~P]
nxt=np.zeros_like(states)
for i,b in enumerate(bits):
    nxt|=b.astype(np.uint32)<<i
image=nxt
for i in range(21):
    image=image[image]
# f^(2^21) lands on a cycle in every component. All cycle vertices remain.
freq=np.bincount(image,minlength=M)
core=set(map(int,np.flatnonzero(freq)))
orbits=[]
while core:
    start=min(core)
    z=start
    cyc=[]
    while z in core:
        cyc.append(z)
        core.remove(z)
        z=int(nxt[z])
    if z!=start:
        raise ValueError('nonperiodic tail')
    on=sum(x>>20 for x in cyc)
    phen='rest' if on==0 else ('growing' if on==len(cyc) else 'intermittent')
    orbits.append((start,len(cyc),int(freq[cyc].sum()),phen,on))
tot=Counter()
for _,period,size,phen,on in orbits:
    tot[phen]+=size
test('all assignments',sum(tot.values())==M,sorted(tot.items()))
test('periodic components',len(orbits)>0,orbits)
test('no fixed state',all(x[1]>1 for x in orbits))
test('independent negative loop',all(6%x[1]==0 or x[1]%2==0 for x in orbits))
for phen in sorted(tot):
    test('share '+phen,0<tot[phen]<=M,Q(tot[phen],M))
a,b,c=s.symbols('a b c',boolean=True)
step=lambda u,v,w:(~v,w,u)
z=(a,b,c)
for j in range(6):
    z=step(*z)
    if j==2:
        test('complement',z==(~a,~b,~c))
test('subcycle',z==(a,b,c))
test('Table S6 disagreement',len(orbits)==12 and len(orbits)!=28,len(orbits))
test('cycle count by fate',Counter(o[3] for o in orbits)==dict(rest=6,intermittent=4,growing=2))
test('exact basins',tot==dict(rest=120960,intermittent=262144,growing=1714048))
test('all cycle states',sum(o[1] for o in orbits)==64)
def pack(f,h,k,j,o,s3):
    values=(f or not h, f or not (k and h),f,f or not h,not f and k,f,
            f or not k,not f,j,f,f,f,f and not k,f or not h,
            (not k if f else k and not h),h,not f and k,o,s3,f,
            (h if f else not k and not h))
    return sum(int(z)<<i for i,z in enumerate(values))
from itertools import product
predicted=set()
for f,h,k,j,o,s3 in product([False,True],repeat=6):
    state=pack(f,h,k,j,o,s3)
    predicted.add(state)
    if nxt[state]!=pack(f,k,h!=f,not o,s3,j):
        raise ValueError('reduced dynamics')
test('periodic core via second parametrization',predicted==set(map(int,np.flatnonzero(freq))))


payload = dict(problem_id='network-modelling-reveals-mechanism-01038srep14739', source_xml_sha256='9b3a3916a2248b06715d0e8b9133d1c33f489e648f7f837e5a7251b248c1d397',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
