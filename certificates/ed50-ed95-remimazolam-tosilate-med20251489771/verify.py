# PMC12120960 · Statistical analysis and Figs. 3–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12120960/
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

from mpmath import iv
iv.dps = 75
I = iv.mpf
def phi(z):
    return iv.exp(-z*z/2)/iv.sqrt(2*iv.pi)
def exactPoint(z):
    # Integral of exp(-t^2/2) on [0,z], including a Taylor remainder.
    t,total=z,z
    for j in range(1,101):
        t=t*(-z*z)/(2*j)
        total+=t/(2*j+1)
    err=abs(t*z*z/202/203)
    return I('0.5')+(total+I([-1,1])*err)/iv.sqrt(2*iv.pi)
def normal(z):
    # On this interval the derivative is positive and bounded above by one.
    x=z.mid
    return exactPoint(x)+I([-1,1])*abs(z-x)

wald={}
def fit(label,offset,unit,levels,counts,start,answers,logit=False):
    assert len(counts)==len(levels) and len(set(levels))>1
    def moments(ab):
        a,b=ab
        g,h=[I(0),I(0)],[[I(0),I(0)] for _ in range(2)]
        for j,(y,n) in zip(levels,counts):
            assert 0 <= y <= n and n>0
            z=a+b*j
            if logit:
                p=1/(1+iv.exp(-z))
                u=y-n*p
                v=-n*p*(1-p)
            else:
                p=normal(z)
                assert p>0 and p<1
                u=phi(z)*(y/p-(n-y)/(1-p))
                v=-z*u-phi(z)**2*(y/p**2+(n-y)/(1-p)**2)
            for r in range(2):
                g[r]+=u*j**r
                for c in range(2):
                    h[r][c]+=v*j**(r+c)
        return g,h
    x=list(map(I,start))
    rad=I('0.0000000001')
    box=[v+I([-1,1])*rad for v in x]
    g,H=moments(x)
    _,B=moments(box)
    D=H[0][0]*H[1][1]-H[1][0]*H[0][1]
    assert D>0
    C=[[H[1][1]/D,-H[0][1]/D],[-H[1][0]/D,H[0][0]/D]]
    for r in range(2):
        move=abs(sum(C[r][j]*g[j] for j in range(2)))
        q=sum(abs(int(r==c)-sum(C[r][j]*B[j][c] for j in range(2))) for c in range(2))
        assert q<I('0.01') and move<rad/100
        check(label+' contraction and self map '+str(r),int(q+move/rad<I('0.02')),1)
    a,b=box
    assert b>0
    det=B[0][0]*B[1][1]-B[1][0]*B[0][1]
    assert det>0
    r0,r1=-1/b/unit,a/b**2/unit
    var=(-r0*r0*B[1][1]+2*r0*r1*B[0][1]-r1*r1*B[0][0])/det
    assert var>0
    wald[label]=((offset-a/b)/unit,var)
    for target,(lo,hi) in answers.items():
        if logit:z=iv.ln(I(target)/(100-target))
        elif target==50:z=I(0)
        else:
            t1,t2={5:('-1.6448536270','-1.6448536269'),90:('1.2815515655','1.2815515656'),95:('1.6448536269','1.6448536270')}[target]
            assert normal(I(t1))<I(target)/100 and normal(I(t2))>I(target)/100
            z=I([t1,t2])
        out=(offset+(z-a)/b)/unit
        assert I(lo)<out and I(hi)>out, str(out)
        check(label+' ED'+str(target)+' in ('+lo+','+hi+')',int(out>I(lo) and out<I(hi)),1)

def observations(label, sequence, final, unit, given, direction, twice_mid):
    from collections import Counter
    n=Counter(sequence)
    outcomes=[int(a>b) for a,b in zip(sequence,sequence[1:])]+[final]
    assert all(abs(x-y)==1 for x,y in zip(sequence,sequence[1:])) or label=='epidural'
    y=Counter(x for x,s in zip(sequence,outcomes) if s)
    for x,b,t in given:
        check(label+' frequency '+str(x),n[x],t)
        check(label+' responses '+str(x),y[x],b)
    assert set(n)==set(x for x,b,t in given)
    pairs=[a+b for a,b,c,d in zip(sequence,sequence[1:],outcomes,outcomes[1:]) if c==direction and c!=d]
    assert pairs==twice_mid
    if pairs:
        mean=R(sum(pairs),2*unit*len(pairs))
        var=sum((R(p,2*unit)-mean)**2 for p in pairs)/(len(pairs)-1)
        check(label+' midpoint mean',mean,R(sum(twice_mid),2*unit*len(twice_mid)))
        check(label+' centered sum',var*(len(pairs)-1),sum(R(p,2*unit)**2 for p in twice_mid)-len(pairs)*mean**2)

observations('younger',[15, 16, 17, 18, 17, 16, 17, 18, 17, 16, 15, 16, 17, 16, 15, 16, 15, 16, 17, 16, 15, 16, 17, 18, 19, 18, 17, 18, 19, 18, 19, 18, 19],1,100,[(15, 0, 5), (16, 4, 9), (17, 4, 8), (18, 3, 7), (19, 4, 4)],0,[35, 35, 33, 31, 33, 37, 37, 37, 37])
fit('younger',17,100,[-2, -1, 0, 1, 2],[(0, 5), (4, 9), (4, 8), (3, 7), (4, 4)],['-0.07110586821298867', '0.5004912902889683'],{50: ('0.171419', '0.171422'), 95: ('0.204284', '0.204287')})

observations('older',[15, 16, 17, 16, 15, 14, 15, 14, 15, 16, 17, 16, 15, 16, 17, 16, 17, 16, 17, 18, 17, 16, 15, 14, 15, 16, 15, 16, 17, 16, 17],1,100,[(14, 0, 3), (15, 3, 8), (16, 4, 11), (17, 7, 8), (18, 1, 1)],0,[33, 29, 33, 33, 33, 35, 31, 33, 33])
fit('older',16,100,[-2, -1, 0, 1, 2],[(0, 3), (3, 8), (4, 11), (7, 8), (1, 1)],['0.05203597977752524', '0.7969477406490537'],{50: ('0.159346', '0.159349'), 95: ('0.179985', '0.179988')})

observations('youngerTrim',[17, 18, 17, 16, 17, 18, 17, 16, 15, 16, 17, 16, 15, 16, 15, 16, 17, 16, 15, 16, 17, 18, 19, 18, 17, 18, 19, 18, 19, 18, 19],1,100,[(15, 0, 4), (16, 4, 8), (17, 4, 8), (18, 3, 7), (19, 4, 4)],0,[35, 35, 33, 31, 33, 37, 37, 37, 37])
fit('youngerTrim',17,100,[-2, -1, 0, 1, 2],[(0, 4), (4, 8), (4, 8), (3, 7), (4, 4)],['-0.03002163053140593', '0.45508401331361403'],{50: ('0.170658', '0.170661'), 95: ('0.206802', '0.206805')})

observations('olderTrim',[16, 17, 16, 15, 14, 15, 14, 15, 16, 17, 16, 15, 16, 17, 16, 17, 16, 17, 18, 17, 16, 15, 14, 15, 16, 15, 16, 17, 16, 17],1,100,[(14, 0, 3), (15, 3, 7), (16, 4, 11), (17, 7, 8), (18, 1, 1)],0,[33, 29, 33, 33, 33, 35, 31, 33, 33])
fit('olderTrim',16,100,[-2, -1, 0, 1, 2],[(0, 3), (3, 7), (4, 11), (7, 8), (1, 1)],['0.07413560911535218', '0.7650422608827457'],{50: ('0.159029', '0.159032'), 95: ('0.180530', '0.180533')})

from math import comb
from itertools import combinations
# Conditional, two-sided permutation test, including ties.
v=[35,35,33,31,33,37,37,37,37]+[33,29,33,33,33,35,31,33,33]
def ustat(t):
    return sum((a>b)*2+(a==b) for a in t for b in v)-81
obs=abs(ustat(v[:9])-81)
ranks=[sum((a>b)*2+(a==b) for b in v) for a in v]
extreme=sum(abs(sum(s0)-162)>=obs for s0 in combinations(ranks,9))
check('permutation count',comb(18,9),48620)
check('exact p below 5 percent',int(extreme*20<48620),1)

# Independent-arm observed-information Wald comparison, separate from the paper's test.
(left,vl),(right,vr)=wald['younger'],wald['older']
z=(left-right)/iv.sqrt(vl+vr)
assert z>0
prob=2*normal(-z)
assert I('.033')<prob<I('.035'),str(prob)
check('conditional Wald probability in (.033,.035)',int(prob>I('.033') and prob<I('.035')),1)
check('exact two-sided permutation numerator',extreme,1226)

payload = dict(problem_id='ed50-ed95-remimazolam-tosilate-med20251489771', tool='SymPy', verified=True,
               source_sha256='5ee133ddaf514ec0ce4669c276d70b67a5c5830062183ff30b2f3096413128ec', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
