# PMC11559227 · Results, Figs. 2–3, Discussion and Conclusion · https://pmc.ncbi.nlm.nih.gov/articles/PMC11559227/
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

observations('epidural',[15, 20, 15, 10, 15, 10, 15, 20, 30, 20, 15, 10, 8, 10, 15, 10, 8, 10, 15, 20, 15, 10, 8, 10, 15, 10, 15, 10, 15],1,20,[(8, 0, 3), (10, 3, 10), (15, 8, 11), (20, 3, 4), (30, 1, 1)],0,[35, 25, 50, 25, 35, 25, 25, 25])
fit('epidural',14,20,[-6, -4, 1, 6, 16],[(0, 3), (3, 10), (8, 11), (3, 4), (1, 1)],['0.14874628337488852', '0.1795968846469802'],{50: ('0.658587', '0.658590'), 90: ('1.015373', '1.015376'), 95: ('1.116517', '1.116520')})

for z,p in [('1.2815515655',90),('1.6448536269',95)]:
    assert normal(I(z))<I(p)/100 and normal(I(z)+I('0.0000000001'))>I(p)/100
    lo=(R(z)+R('2.366'))/R('3.592')
    hi=lo+R('0.0000000001')/R('3.592')
    check('published inverse '+str(p),int(bool(R('1.015')<lo<hi<R('1.016') if p==90 else R('1.116')<lo<hi<R('1.117'))),1)
check('published linear predictor at 1.105',R('3.592')*R('1.105')-R('2.366'),R('1.60316'))
assert I('.945')<normal(I('1.60316'))<I('.946')

payload = dict(problem_id='effective-dose-epidural-hydromorphone-2147jprs480917', tool='SymPy', verified=True,
               source_sha256='18d709fa34b771e6a4e2496fb029c161a37d6057a31a76aa55e96d115fae3a87', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
