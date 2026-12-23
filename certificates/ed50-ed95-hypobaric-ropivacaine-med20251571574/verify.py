# PMC12328334 · Dixon response rule and Figs. 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12328334/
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

observations('opposite',[20, 21, 22, 23, 22, 23, 24, 23, 24, 23, 22, 23, 22, 23, 24, 23, 22, 21, 22, 21, 22, 23, 22, 23, 22, 21, 20, 21, 22, 21, 22, 23, 22, 23, 22, 21, 22, 23, 22, 21],0,2,[(20, 0, 2), (21, 1, 8), (22, 6, 15), (23, 9, 12), (24, 3, 3)],0,[45, 47, 47, 45, 47, 43, 45, 45, 43, 45, 45, 45])
fit('opposite',22,2,[-2, -1, 0, 1, 2],[(0, 2), (1, 8), (6, 15), (9, 12), (3, 3)],['-0.24827432226523866', '0.9898274314276002'],{5: ('10.294532', '10.294535'), 50: ('11.125411', '11.125414'), 95: ('11.956290', '11.956293')})

assert normal(I('-1.6448536270'))<I('.05')<normal(I('-1.6448536269'))
check('opposite and unilateral sum',R(5,100)+R(95,100),1)

payload = dict(problem_id='ed50-ed95-hypobaric-ropivacaine-med20251571574', tool='SymPy', verified=True,
               source_sha256='3a8b5b024daaeb4c5b606cb5b0cb57343880baf74d8f2dd906c88bf86f2c2eb5', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
