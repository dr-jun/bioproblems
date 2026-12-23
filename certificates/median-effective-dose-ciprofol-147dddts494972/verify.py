# PMC12051986 · Modified Dixon design, Figs. 2–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12051986/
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
    # Evaluate at the two endpoints by monotonicity.
    return I([exactPoint(z.a).a,exactPoint(z.b).b])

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

observations('nonObese',[40, 39, 38, 37, 36, 35, 34, 33, 32, 33, 32, 33, 34, 35, 36, 35, 34, 35, 34, 33, 34, 35, 34, 35, 36, 37, 36, 35, 34, 35, 36, 37, 36, 35, 36, 37],1,100,[(32, 0, 2), (33, 2, 4), (34, 2, 7), (35, 5, 9), (36, 4, 7), (37, 4, 4), (38, 1, 1), (39, 1, 1), (40, 1, 1)],0,[65, 71, 69, 69, 73, 73, 73])
fit('nonObese',35,100,[-3, -2, -1, 0, 1, 2, 3, 4, 5],[(0, 2), (2, 4), (2, 7), (5, 9), (4, 7), (4, 4), (1, 1), (1, 1), (1, 1)],['0.13767973245538428', '0.4425970057454425'],{50: ('0.346888', '0.346891'), 95: ('0.384051', '0.384054')})

observations('obese',[40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 31, 32, 31, 30, 31, 30, 29, 28, 29, 28, 29, 28, 27, 28, 27, 26, 27, 26, 25, 26, 27, 28, 29],1,100,[(25, 0, 1), (26, 1, 3), (27, 2, 4), (28, 2, 5), (29, 4, 4), (30, 1, 3), (31, 3, 4), (32, 2, 2), (33, 1, 1), (34, 1, 1), (35, 1, 1), (36, 1, 1), (37, 1, 1), (38, 1, 1), (39, 1, 1), (40, 1, 1)],0,[63, 61, 57, 57, 55, 53, 57])
fit('obese',28,100,[-3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],[(0, 1), (1, 3), (2, 4), (2, 5), (4, 4), (1, 3), (3, 4), (2, 2), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)],['0.04830938166858774', '0.29758558426832055'],{50: ('0.278375', '0.278378'), 95: ('0.333648', '0.333651')})

# Independent-arm observed-information Wald comparison, separate from the paper's test.
(left,vl),(right,vr)=wald['nonObese'],wald['obese']
z=(left-right)/iv.sqrt(vl+vr)
assert z>0
prob=2*normal(-z)
assert I('0')<prob<I('.00001'),str(prob)
check('conditional Wald probability in (0,.00001)',int(prob>I('0') and prob<I('.00001')),1)

payload = dict(problem_id='median-effective-dose-ciprofol-147dddts494972', tool='SymPy', verified=True,
               source_sha256='ded33921b4831fb5ae3779fb21239758ec8d86051c03fc993490c22d132c2623', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
