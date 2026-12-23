# PMC10334609 · Scope and model assumptions, Tables 1–3, Results and Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC10334609/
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

envelope('genome',[13446, 11071, 12892],['3.75', '3.81', '3.79'],[None, ['0', None], None],[(0, 1), (3281, 1)])


for k,(c,d,n,t) in enumerate([(-2375,6,2751,2203),(-554,4,755,416),(-1821,2,1996,1787)]):
    m=3281*R(d,100)-c
    check('imbalance one GDP '+str(k),int(bool(abs(m-n)>1+R(3281,100))),1)
    check('imbalance at zero '+str(k),int(abs(c+t)>1),1)
check('transitivity',2751-755,1996)
check('clinical criteria proportion',int(bool(R('29.55')<R(298100,10086)<R('29.56'))),1)
check('conditional age weight',R(421-288,750-288),R(19,66))

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('genome',[13446, 11071, 12892],['3.75', '3.81', '3.79'],0,1,1,'.01')

robust('genome',[13446, 11071, 12892],['3.75', '3.81', '3.79'],3281,1,1,'.01')

payload = dict(problem_id='cost-utility-genomic-profiling-12962023004495', tool='SymPy', verified=True,
               source_sha256='88b2df89ec64e2639f79440f3252a5de3f07d2441e50aff0d41afa14ff72642e', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
