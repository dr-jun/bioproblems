# PMC12078126 · Partitioned survival model and results, Tables 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12078126/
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

envelope('china',['21600.45', '26362.55'],['1.26', '1.60'],[['0', '238105/17'], ['238105/17', None]],[('36627.25', 1)])

envelope('us',['197084.99', '289785.47'],['1.26', '1.60'],[['0', '4635024/17'], ['4635024/17', None]],[(100000, 0), (150000, 0)])

envelope('disc0x',[0, '49761.16'],[0, '.34'],[['0', '2488058/17'], ['2488058/17', None]],[(150000, 1)])

envelope('disc1x',[0, '64074.21'],[0, '.34'],[['0', '6407421/34'], ['6407421/34', None]],[(150000, 0)])

envelope('disc2x',[0, '78387.38'],[0, '.34'],[['0', '3919369/17'], ['3919369/17', None]],[(150000, 0)])

envelope('disc3x',[0, '50432.26'],[0, '.34'],[['0', '2521613/17'], ['2521613/17', None]],[(150000, 1)])

envelope('disc4x',[0, '50512.34'],[0, '.34'],[['0', '2525617/17'], ['2525617/17', None]],[(150000, 1)])


for j,(a,b) in enumerate([('92700.48','272852.59'),('49761.16','146465.16'),('64074.21','188594.81'),('78387.38','230723.70'),('50432.26','148441.23'),('50512.34','148676.93')]):
    check('implied US QALY '+str(j),int(bool(R('.339')<R(a)/R(b)<R('.341'))),1)
check('middle amount from adjacent reductions',(R('49761.16')+R('78387.38'))/2,R('64074.27'))
check('joint price residual',R('92700.48')-3*(R('92700.48')-R('78387.38'))/1-R('49761.16'),R('.02'))

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('china',['21600.45', '26362.55'],['1.26', '1.60'],'36627.25',1,'.01','.01')

robust('us',['197084.99', '289785.47'],['1.26', '1.60'],100000,0,'.01','.01')

robust('us',['197084.99', '289785.47'],['1.26', '1.60'],150000,0,'.01','.01')

robust('disc1x',[0, '64074.21'],[0, '.34'],150000,0,'.01','.01')

robust('disc2x',[0, '78387.38'],[0, '.34'],150000,0,'.01','.01')

payload = dict(problem_id='camrelizumab-plus-rivoceranib-versus-har20251404389', tool='SymPy', verified=True,
               source_sha256='6c5a3e1659c541bbd05123e85bb49a4ef43e12de63c6f7ff513691d75ad972eb', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
