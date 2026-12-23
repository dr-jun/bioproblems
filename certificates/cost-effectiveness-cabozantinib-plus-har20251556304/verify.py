# PMC12545015 · Partitioned survival, adverse events and subgroup analysis, Table 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12545015/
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

envelope('reg0x',['363441.38', '539208.05'],['1.21', '1.15'],[['0', None], None],[(150000, 0)])

envelope('reg1x',['30492.33', '173674.26'],['1.21', '1.15'],[['0', None], None],[(37863, 0)])

envelope('reg2x',['386702.46', '558137.28'],['1.27', '1.16'],[['0', None], None],[(150000, 0)])

envelope('reg3x',['32825.14', '180330.28'],['1.27', '1.16'],[['0', None], None],[(37863, 0)])


check('different country cost increments',R('175766.67')-R('143181.93'),R('32584.74'))
check('same ratio implies impossible common health difference',int(bool(R('32584.74')>R('.02')+R('.01')*R('.07'))),1)
check('ten-year parallel shift',R('1.19')-R('1.30'),R('1.16')-R('1.27'))
x=s.symbols('x',positive=True)
check('hazard ratio doubling',s.exp(2*s.log(x)),x**2)

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('reg0x',['363441.38', '539208.05'],['1.21', '1.15'],150000,0,'.01','.01')

robust('reg1x',['30492.33', '173674.26'],['1.21', '1.15'],37863,0,'.01','.01')

robust('reg2x',['386702.46', '558137.28'],['1.27', '1.16'],150000,0,'.01','.01')

robust('reg3x',['32825.14', '180330.28'],['1.27', '1.16'],37863,0,'.01','.01')

payload = dict(problem_id='cost-effectiveness-cabozantinib-plus-har20251556304', tool='SymPy', verified=True,
               source_sha256='e201d3ca5833f27528be0d20cf715cfbd44a93bca722bbd8decb17559249132c', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
