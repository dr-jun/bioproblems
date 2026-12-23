# PMC10625044 · Model and cost-effectiveness outcomes, Tables 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10625044/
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

envelope('discounted',[189648, 179485],['11.8', '12.4'],[None, ['0', None]],[(0, 1), (50000, 1)])

envelope('gross',[276218, 262593],['15.7', '16.7'],[None, ['0', None]],[(0, 1), (50000, 1)])


check('sum of reported intervention minus usual',7318+2270-17264-2487,-10163)
check('joint rounding witness',R('179485.45')-R('189647.55'),R('-10162.1'))
check('eligible initial population',92100000//2,46050000)
check('initial cohort share of reported national savings',46050000*10162,467960100000)
check('incident and timing residual on matched basis',1137000000000-46050000*10162,669039900000)
check('largest positive sensitivity ratio',max([16987,2093,14572,6548,21995,14895,24076]),24076)

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('discounted',[189648, 179485],['11.8', '12.4'],0,1,1,'.1')

robust('discounted',[189648, 179485],['11.8', '12.4'],50000,1,1,'.1')

robust('gross',[276218, 262593],['15.7', '16.7'],0,1,1,'.1')

robust('gross',[276218, 262593],['15.7', '16.7'],50000,1,1,'.1')

payload = dict(problem_id='cost-effectiveness-pharmacist-prescrib-kopen202341408', tool='SymPy', verified=True,
               source_sha256='be59e8e4595499de3d971e88f68c98f45c29a13ede81035b9aa14cf029c1b587', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
