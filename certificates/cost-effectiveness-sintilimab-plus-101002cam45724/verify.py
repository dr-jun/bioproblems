# PMC10417160 · Economic evaluation and main outcome Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10417160/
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

envelope('outside',['27083.10', '44635.28'],['.97', '1.30'],[['0', '1755218/33'], ['1755218/33', None]],[(38334, 0)])

envelope('covered',['24323.41', '42399.33'],['.97', '1.30'],[['0', '1807592/33'], ['1807592/33', None]],[(38334, 0)])


p,d,t,c,e=s.symbols('p d t c e')
check('comparator-only decrease',(c-t*(p-d))/e-(c-t*p)/e,t*d/e)
check('three-week acquisition price',R('59.964')*21,R('1259.244'))
for i,c,b in [(0,'17552.17','52817.89'),(1,'18075.93','54393.97')]:
    check('implied added QALY '+str(i),int(bool(R('.325')<R(c)/R(b)<R('.335'))),1)
check('favourability reversal gap',R('18075.92')-R('17552.18'),R('523.74'))

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('outside',['27083.10', '44635.28'],['.97', '1.30'],38334,0,'.01','.01')

robust('covered',['24323.41', '42399.33'],['.97', '1.30'],38334,0,'.01','.01')

payload = dict(problem_id='cost-effectiveness-sintilimab-plus-101002cam45724', tool='SymPy', verified=True,
               source_sha256='581ae3c49e50e4d06f57cd9429ea4a24bf91217955ae0f18a9d8da1389a97599', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
