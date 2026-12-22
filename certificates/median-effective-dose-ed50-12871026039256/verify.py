# PMC13330203 · Dose allocation, Statistical analysis, Fig. 2 and Table 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13330203/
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

def series(name, start, sequence, step, expected):
    x = start
    pairs, doses = [], []
    for j, event in enumerate(sequence):
        doses.append(x)
        if sequence[j:j+2]=='FS':
            pairs.append(2*x+1)
        x += 1 if event=='F' else -1
    check(name+' pairs',len(pairs),len(expected))
    for j,(a,b) in enumerate(zip(pairs,expected)):
        check(name+' pair '+str(j+1),a,b)
    check(name+' n',len(doses),sequence.count('F')+sequence.count('S'))
    return [(sum(c=='S' for d,c in zip(doses,sequence) if d==j),doses.count(j)) for j in sorted(set(doses))], [R(p,2*step) for p in pairs]

trial, trialPairs = series('trial', 16, 'SSFFFFSSSSFFSFFSFFFSSSFFSSSFSSFS', 40, [35, 31, 33, 37, 35, 31, 29])
# Interval score enclosure on a closed box. Scaling by the inverse
# midpoint Hessian yields a contraction of that same box.
from mpmath import iv
iv.dps = 55
I = iv.mpf
def phi(z):
    return iv.exp(-z*z/2)/iv.sqrt(2*iv.pi)
def normal(z):
    # Integral of exp(-t^2/2) on [0,z], including a Taylor remainder.
    t,total=z,z
    for j in range(1,51):
        t=t*(-z*z)/(2*j)
        total+=t/(2*j+1)
    err=abs(t*z*z/102/103)
    return I('0.5')+(total+I([-1,1])*err)/iv.sqrt(2*iv.pi)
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
    rad=I('0.00000001')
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
            t1,t2={90:('1.28155156','1.28155157'),95:('1.64485362','1.64485363')}[target]
            assert normal(I(t1))<I(target)/100 and normal(I(t2))>I(target)/100
            z=I([t1,t2])
        out=(offset+(z-a)/b)/unit
        assert I(lo)<out and I(hi)>out, str(out)
        check(label+' ED'+str(target)+' in ('+lo+','+hi+')',int(out>I(lo) and out<I(hi)),1)
check('primary',sum(trialPairs)/7,R(33,80))
check('successes',sum(y for y,n in trial),17)
check('both adjacent grid bounds exclude rounding',int(221*10000<3965*560<3975*560<223*10000),1)
fit('logistic',16,40,range(-2,4),trial,['0.07391471257798206','0.5949250808082113'],{50:('0.39689','0.39690'),95:('0.52062','0.52064')},True)

payload = dict(problem_id='median-effective-dose-ed50-12871026039256', tool='SymPy', verified=True,
               source_sha256='93e013d7f9870bd8db687a2b5ee7b161679bda2b3a8e08c34466d7ee34e755b5', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
