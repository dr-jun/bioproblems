# PMC9619174 · Model inputs, Table 2 and supplementary eTable 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9619174/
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

envelope('us',[553669, 575978],['2.682', '4.354'],[['0', '2788625/209'], ['2788625/209', None]],[(150000, 1)])

envelope('china',[267389, 578419],['2.682', '4.354'],[['0', '2046250/11'], ['2046250/11', None]],[(37653, 0)])

us=[118067,132121,132121,132121,146573,118067,111188,146573,78234,153950]
cn=[302473,289841,289841,289841,302474,302473,271544,302474,242738,308922]
check('US subgroup threshold count',sum(x<150000 for x in us),9)
check('China subgroup threshold count',sum(x<37653 for x in cn),0)
for country,c,rL,rQ in [('US',22309,7982,13342),('China',311030,111270,186017)]:
    for t,delta,ratio in [('LY',2796,rL),('QALY',1672,rQ)]:
        check(country+' '+t+' printing compatible',int(bool((c-1)/(R(delta+1,1000)) < ratio) and bool(ratio < (c+1)/(R(delta-1,1000)))),1)

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('us',[553669, 575978],['2.682', '4.354'],150000,1,1,'.001')

robust('china',[267389, 578419],['2.682', '4.354'],37653,0,1,'.001')
# Joint feasibility differs from checking each country separately.
check('no common LY increment',int(bool(R(223100*2,159630)<R(3110290,1112705))),1)
check('US LY corrected',s.floor(R(22309000,2796)+R(1,2)),7979)
check('China LY corrected',s.floor(R(311030000,2796)+R(1,2)),111241)
check('later US',575978-761772,-185794)
check('later China',578419-299452,278967)
check('US rounded from printed totals',s.floor(-R(185794000,1672)+R(1,2)),-111121)
check('China breakpoint',R(278967000,1672),R(34870875,209))

payload = dict(problem_id='trastuzumab-deruxtecan-versus-trastuzu-reast202210010', tool='SymPy', verified=True,
               source_sha256='8a0f8b00d41015f8bec7317b95f5779ec0254328bd35d0215e2bfead99ceb6cb', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
