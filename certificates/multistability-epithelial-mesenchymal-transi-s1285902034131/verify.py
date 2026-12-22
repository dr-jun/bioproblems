"""Exact checks. PMC7041120, Eq. (2), Figs. 2–7, parameter graphs and EMT model. https://pmc.ncbi.nlm.nih.gov/articles/PMC7041120/"""
from pathlib import Path
import hashlib
import json
import sympy as s

checks = []
def check(name, expr):
    v = s.simplify(expr)
    if v != 0:
        raise ArithmeticError((name, v))
    checks.append(dict(identity=name, residual=str(v)))

from itertools import permutations,combinations_with_replacement,product
from collections import Counter
from math import factorial,prod

def tables(a,b):
    # Logarithms turn product thresholds into cuts of positive subset sums.
    funcs=set()
    for w in permutations({1:(1,),2:(1,2),3:(2,3,4)}[a]):
        for ww in ([w,tuple(6 if x==4 else x for x in w)] if a==3 else [w]):
            order=sorted(range(2**a),key=lambda i:sum(y for j,y in enumerate(ww) if i>>j&1))
            for v in combinations_with_replacement(range(b+1),2**a):
                f=[0]*(2**a)
                for i,j in zip(order,v):
                    f[i]=j
                funcs.add(tuple(f))
    return sorted(funcs)
def ess(f,b):
    return f[0]==0 and f[-1]==b and all(any(f[i]!=f[i|bit] for i in range(len(f))) for bit in (1,2,4) if bit<len(f))
nodes=[(3,3),(2,3),(2,1),(1,2),(2,1),(2,2)] # z s g o m1 m2
Fs=[tables(a,b) for a,b in nodes]
Es=[[f for f in F if ess(f,b)] for F,(a,b) in zip(Fs,nodes)]
from functools import lru_cache
@lru_cache(None)
def masks(i,arg,general):
    targets=[s if i else z for z in range(4) for s in range(4)]
    ans=Counter()
    for f in Fs[i] if general else Es[i]:
        mask=sum(1<<j for j,(p,u) in enumerate(zip(arg,targets)) if f[p]==u)
        ans[mask,1+sum(f) if general else 1]+=1
    return list((p,v,c) for (p,v),c in ans.items())

def solve(which):
    hist=Counter()
    base=range(1,4)
    idx=[(z,ss) for z in range(4) for ss in range(4)]
    for (zo,z1,z2),(sz,s1,s2),(oz,og),(mz,mg) in product(permutations(base),permutations(base),permutations((1,2)),permutations((1,2))):
        for G,O,M1,M2 in product(Fs[2] if which==2 else Es[2],Fs[3] if which==3 else Es[3],Es[4],Es[5]):
            zi=[];si=[]
            for z,ss in idx:
                o=O[int(z<zo)]
                m1=M1[(z<z1)+2*(ss<s1)]
                m2=M2[(z<z2)+2*(ss<s2)]
                g=G[(o<og)+2*(m2<mg)]
                zi.append((ss>=sz)+2*(o<oz)+4*(m2<mz))
                si.append(g+2*(m1==0))
            A=masks(0,tuple(zi),which==0)
            B=masks(1,tuple(si),which==1)
            layer=1+sum(G) if which==2 else 1+sum(O) if which==3 else 1
            for p,l,c in A:
                for q,m,d in B:
                    v=p&q
                    tag=int(bool(v&1) and O[1]==2)+2*int(bool(v&32768) and O[0]==0)
                    hist[layer*l*m,v.bit_count(),tag]+=c*d
    return hist
# All factors unrestricted. Coordinates are determined by z and s.
@lru_cache(None)
def maskSet(i,arg):
    ans=Counter()
    for a,_,c in masks(i,arg,True):
        ans[a]+=c
    return ans
@lru_cache(None)
def allS(bits):
    result=Counter()
    for v,n in bits:
        for p,c in maskSet(1,v).items():
            result[p]+=c*n
    return tuple(sorted(result.items()))
def unrestricted():
    # For each fixed outgoing threshold order, O, and m2, the choice of
    # (G,m1,S) is independent of Z. Compress equal fixed-point sets.
    hist=Counter()
    base=range(1,4)
    idx=[(z,ss) for z in range(4) for ss in range(4)]
    for (zo,z1,z2),(sz,s1,s2),(oz,og),(mz,mg) in product(permutations(base),permutations(base),permutations((1,2)),permutations((1,2))):
        for O,M2 in product(Fs[3],Fs[5]):
            zi=[];gi=[];mi=[]
            for z,ss in idx:
                o=O[int(z<zo)]
                mi.append((z<z1)+2*(ss<s1))
                m2=M2[(z<z2)+2*(ss<s2)]
                gi.append((o<og)+2*(m2<mg))
                zi.append((ss>=sz)+2*(o<oz)+4*(m2<mz))
            R=Counter(tuple(G[g]+2*(M1[m]==0) for g,m in zip(gi,mi)) for G,M1 in product(Fs[2],Fs[4]))
            B=allS(tuple(sorted(R.items())))
            dz=int(O[1]==2)+32768*int(O[0]==0)
            for p,c in maskSet(0,tuple(zi)).items():
                for q,d in B:
                    v=p&q
                    hist[v.bit_count(),(v&dz).bit_count()]+=c*d
    return hist
total=prod(len(f)*factorial(b) for f,(a,b) in zip(Fs,nodes))
check("full parameter graph",s.Integer(total)-21990528000)
for i,label in enumerate(["Zeb1","Snail1","TGF","Ovol2","miR34a","miR200"]):
    check(label+" essential",len(Es[i])-[382,14,2,1,2,7][i])
for i in [-1,0,1,2,3]:
    data=solve(i)
    check(f"case {i} parameter product",sum(data.values())-prod(len(Fs[j] if j==i else Es[j])*factorial(b) for j,(a,b) in enumerate(nodes)))
    check(f"case {i} maximum",max(c for l,c,t in data)-[7,7,8,8,7][i])
    if i==-1:
        check("essential E and M",sum(v for (l,c,t),v in data.items() if c<2 or t!=3))
        check("essential seven states",data[1,7,3]-11960)
    if i==0:
        check("Zeb1 last layer monostable M",data[25,1,2]-35280)
        check("Zeb1 last layer size",sum(v for (l,c,t),v in data.items() if l==25)-56448)
        check("Zeb1 layer 23 E absent",sum(v for (l,c,t),v in data.items() if l>=23 and t&1))
    if i==1:
        check("Snail1 layer 11 E absent",sum(v for (l,c,t),v in data.items() if l>=11 and t&1))
    if i==2:
        check("TGF middle coexistence",sum(v for (l,c,t),v in data.items() if 2<=l<=4 and t!=3))
        check("TGF eight fixed points",data[3,8,3]-2252)
    if i==3:
        check("Ovol2 eight fixed points",data[2,8,2]+data[4,8,1]-2252)
    for layer in sorted({l for l,c,t in data}):
        totals=[sum(v for (l,c,t),v in data.items() if l==layer and c==j) for j in range(1,9)]
        e,m=[sum(v for (l,c,t),v in data.items() if l==layer and t&bit) for bit in [1,2]]
        check(f"case {i} layer {layer}: k=1..8 {totals} E={e} M={m}",
              sum(totals)-sum(v for (l,c,t),v in data.items() if l==layer))
hist=unrestricted()
check("unrestricted sum",sum(hist.values())-total)
check("unrestricted maximum",max(c for c,t in hist)-8)
check("eight intermediates, neither E nor M",hist[8,0]-46664)
check("Zeb1 last layer complementary fraction",1-s.Rational(35280,56448)-s.Rational(3,8))

payload = dict(problem_id="multistability-epithelial-mesenchymal-transi-s1285902034131", tool="SymPy", checks=checks,
               source_sha256="ce29a5722be8f44c646b8bbb1f1e526d37301f1707b1be56531578990c8fb213", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
