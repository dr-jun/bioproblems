# PMC11635161 · Methods, Table 2 and Fig. 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11635161/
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
fit('noPainN',14,100,[-4, -2, 0, 3, 6],[(3, 15), (4, 15), (8, 15), (11, 15), (13, 15)],['-0.04621082462540059', '0.20705098791920082'],{50: ('0.142230', '0.142233'), 95: ('0.221672', '0.221675')})
fit('reliefN',14,100,[-4, -2, 0, 3, 6],[(5, 15), (9, 15), (11, 15), (13, 15), (15, 15)],['0.616631827210857', '0.24553923750958206'],{50: ('0.114885', '0.114888'), 95: ('0.181875', '0.181878')})
fit('noPainA',14,100,[-4, -2, 0, 3, 6],[(1, 15), (3, 15), (5, 15), (8, 15), (11, 15)],['-0.5143687917851527', '0.1980854217501448'],{50: ('0.165966', '0.165969'), 95: ('0.249003', '0.249006')})
fit('reliefA',14,100,[-4, -2, 0, 3, 6],[(3, 15), (6, 15), (9, 15), (12, 15), (14, 15)],['0.17306398201538375', '0.23141967073135233'],{50: ('0.132520', '0.132523'), 95: ('0.203597', '0.203600')})

controls=[(3,2,9,1),(4,5,5,1),(8,3,3,1),(11,2,2,0),(13,2,0,0)]
anxiety=[(1,2,10,2),(3,3,7,2),(5,4,5,1),(8,4,3,0),(11,3,1,0)]
for name,t,counts in [('N',controls,[5,9,11,13,15]),('A',anxiety,[3,6,9,12,14])]:
    for j,r in enumerate(t):
        check(name+' total '+str(j),sum(r),15)
        check(name+' relief '+str(j),sum(r[:2]),counts[j])
check('reported ratio',R(133,114),R(7,6))
check('reported point difference',R(133-114,1000),R('.019'))
check('observed adjacent ratios equal 1.2',sum(int(R(b,a)==R(6,5)) for a,b in zip([10,12,14,17],[12,14,17,20])),1)

# Independent-arm observed-information Wald comparison, separate from the paper's test.
(left,vl),(right,vr)=wald['reliefA'],wald['reliefN']
z=(left-right)/iv.sqrt(vl+vr)
assert z>0
prob=2*normal(-z)
assert I('.104')<prob<I('.106'),str(prob)
check('conditional Wald probability in (.104,.106)',int(prob>I('.104') and prob<I('.106')),1)

payload = dict(problem_id='preoperative-anxiety-impact-median-147dddts482019', tool='SymPy', verified=True,
               source_sha256='ba62443084860929cec2389303db257de48d76abd622638ba5d8ace93326fd4e', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
