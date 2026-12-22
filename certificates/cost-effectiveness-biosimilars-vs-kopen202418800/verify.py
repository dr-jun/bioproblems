# PMC11208978 · Model inputs, QALY mapping, Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11208978/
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

def envelope(label,c,y,expected,prices):
    c,y=list(map(R,c)),list(map(R,y))
    assert len(c)==len(y)==len(expected)
    # All line intersections, all open cells, and the infinite tail.
    knots={R(0)}
    for i in range(len(c)):
        for j in range(i):
            if y[i]!=y[j]:
                t=(c[i]-c[j])/(y[i]-y[j])
                if t>=0:knots.add(t)
    grid=sorted(knots)
    pts=knots|{(a+b)/2 for a,b in zip(grid,grid[1:])}|{grid[-1]+1}
    for i,r in enumerate(expected):
        if r:
            l,h=r
            assert R(l)>=0 and (h is None or R(l)<=R(h))
        for w in pts:
            ok=all(w*(y[i]-z)>=c[i]-d for z,d in zip(y,c))
            matched=bool(r and R(r[0])<=w and (r[1] is None or w<=R(r[1])))
            assert ok==matched
        check(label+' strategy '+str(i)+' partition tested',len(pts),2*len(grid))
    for w,best in prices:
        v=[R(w)*q-d for q,d in zip(y,c)]
        assert max(v)==v[best]
        check(label+' threshold '+str(w)+' margin',v[best]-max(v[:best]+v[best+1:]),R(w)*y[best]-c[best]-sorted(v)[-2])

envelope('life',[154632, 152326, 145419],['14.82', '15.35', '15.55'],[None, None, ['0', None]],[(0, 2), (48555, 2), (80000, 2)])

h,d=s.symbols('h d')
u=lambda x:R('.74')-R('.17')*x
check('HAQ-DI response',u(h+d)-u(h),-R('.17')*d)
check('HAQ-DI maximum disability utility',u(3),R('.23'))
check('adalimumab over infliximab',48555*R('.20')+6907,16618)
for name,c,g,ic in [('IFX',-2306,53,-4351),('ADA',-9213,73,-12621)]:
    check('ICER integer '+name,int(abs(c*100-ic*g)*2<g),1)

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('life',[154632, 152326, 145419],['14.82', '15.35', '15.55'],0,2,1,'.01')

robust('life',[154632, 152326, 145419],['14.82', '15.35', '15.55'],48555,2,1,'.01')

robust('life',[154632, 152326, 145419],['14.82', '15.35', '15.55'],80000,2,1,'.01')

payload = dict(problem_id='cost-effectiveness-biosimilars-vs-kopen202418800', tool='SymPy', verified=True,
               source_sha256='8c366300d68540902f35872023677f9b0f5b88e279ad3409ba7a57bfea32bafa', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
