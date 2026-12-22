"""Exact checks. PMC10093226, Table S1 p. 2, sections 2.1, 3.2–3.7 and Figs. 2–6. https://pmc.ncbi.nlm.nih.gov/articles/PMC10093226/"""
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

# Table S1. A bit is one assignment to the feedback variables. All remaining
# expressions are evaluated in topological order including fixed interventions.
names="atm ampk mdm p53 A inp K p21 wip rb myc wwp tert e2f cdc sirt cyc wee tug mir pten akt m1 m2 ulk bcl puma bax cas".split()
cut="atm p53 A K p21 myc e2f pten akt m1 m2".split()
size=2**len(cut)
ALL=(1<<size)-1
masks={x:sum(1<<i for i in range(size) if i>>j&1) for j,x in enumerate(cut)}
def fixed(damage,clamps):
    valid=ALL
    out={}
    def val(x,rhs):
        nonlocal valid
        rhs=ALL*clamps[x] if x in clamps else rhs&ALL
        if x in masks:
            valid &= ~(masks[x]^rhs)
        out[x]=rhs
        return rhs
    t,p,a,k,h,m,e,q,b,c,v=[masks[x] for x in cut]
    w=val("wip",a)
    g=val("ampk",t&~w)
    f=val("inp",k|a)
    u=val("sirt",e)
    z=val("wwp",m)
    o=val("wee",~b)
    y=val("tug",p)
    i=val("mir",~y|e)
    l=val("cdc",(~t|~g)&~o&~q)
    j=val("cyc",l&~o&~q&~h)
    r=val("rb",~(l&j))
    n=val("mdm",(~w|p)&~t&~i&~q&b)
    x=val("tert",(b|m)&~p&~q)
    U=val("ulk",~v&~c&g)
    P=val("puma",k&~i)
    B=val("bcl",~P&e&~k)
    X=val("bax",~B&k)
    C=val("cas",~(B&h)&X)
    val("atm",(damage*ALL)&(~w|~l|e))
    val("p53",t|(~n&g&~x))
    val("A",~u&~k&(p|~f))
    val("K",~a&(~u|~w)&p)
    val("p21",a|(~m&~b&~C&g))
    val("myc",(e|g|b)&~r&~h)
    val("e2f",(~r&((l&t)|~u|~q))|m)
    val("pten",~i&(t|k)&~z)
    val("akt",~q|v)
    val("m1",b&~(U&g))
    val("m2",b|(~q&(~c|~u|~x|~g)))
    assert set(names)==set(out)
    while valid:
        bit=valid&-valid
        yield {x:int(bool(out[x]&bit)) for x in names}
        valid-=bit
def signature(d):
    return ''.join(str(d[x]) for x in 'p53 pten A p21 K cas ulk m1 m2 e2f'.split())
from itertools import combinations,product
from collections import Counter
wt=sorted(['1100110110','1100111000','1111000000','1111000110'])
for damage,clamp,answer in [
 (0,{},['0000000111']),(1,{},wt),(1,{'p53':0},[]),
 (1,{'p53':1},sorted(wt+['1011000110'])),(1,{'pten':0},['1000110110']),
 (1,{'pten':1},wt),(1,{'mir':0,'tug':1},wt),(1,{'mir':1,'tug':0},['1000110110']),
 (1,{'pten':0,'tug':1},['1000110110']),(1,{'pten':1,'tug':0},wt)]:
    check("signatures "+str((damage,clamp,answer)),int(sorted(map(signature,fixed(damage,clamp)))!=answer))
expected={(0,1):[9,45,1,0,3],(0,2):[367,1058,76,22,95,6],
 (1,1):[1,8,8,2,35,4],(1,2):[56,380,357,94,616,117,4]}
for (d,r),hist in expected.items():
    counts=Counter(len(list(fixed(d,dict(zip(g,bb))))) for g in combinations(names,r) for bb in product([0,1],repeat=r))
    check("input, clamps, histogram "+str((d,r,hist)),int(counts!=Counter(dict(enumerate(hist)))))
    check("all perturbations "+str((d,r)),sum(hist)-s.binomial(29,r)*2**r)
a,e=s.symbols("A E2F1")
check("KO core impossible if E2F1=0",int(s.satisfiable(s.Equivalent(a,~a&~e)&~e) is not False))

payload = dict(problem_id="quadra-stable-dynamics-p53-0cells12071085", tool="SymPy", checks=checks,
               source_sha256="69505b2b6084496bb22fce32e5976cb69674ad6e48abe4b7873de29ba8b168b0", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
