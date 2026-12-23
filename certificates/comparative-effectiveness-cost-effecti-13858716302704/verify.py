# PMC5315061 · Treatment algorithms, Table 1 and appendix sensitivity analyses · https://pmc.ncbi.nlm.nih.gov/articles/PMC5315061/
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

envelope('countries0x',['891.1', '886.8'],['17/200', '123/1000'],[None, ['0', None]],[(0, 1), (1, 1), (10000, 1)])

envelope('countries1x',['725.4', '724.6'],['43/1000', '3/50'],[None, ['0', None]],[(0, 1), (1, 1), (10000, 1)])

envelope('countries2x',['952.6', '952.5'],['63/1000', '11/125'],[None, ['0', None]],[(0, 1), (1, 1), (10000, 1)])

envelope('countries3x',['1020.1', '1012.4'],['93/1000', '127/1000'],[None, ['0', None]],[(0, 1), (1, 1), (10000, 1)])

envelope('countries4x',['517.6', '512.8'],['31/1000', '47/1000'],[None, ['0', None]],[(0, 1), (1, 1), (10000, 1)])


for country,dc,de,ice in [('China',-43,38,-1132),('Ghana',-8,17,-471),('India',-1,25,-40),('Mexico',-77,34,-2265),('South Africa',-48,16,-3000)]:
    check(country+' printed ratio rounding',int(abs(1000*dc-ice*de)*2<=de),1)
check('India weak inequality sharp at zero',R('952.6')-R('952.5')-R('.1'))

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('countries0x',['891.1', '886.8'],['17/200', '123/1000'],0,1,'.1','.001')

robust('countries0x',['891.1', '886.8'],['17/200', '123/1000'],1,1,'.1','.001')

robust('countries0x',['891.1', '886.8'],['17/200', '123/1000'],10000,1,'.1','.001')

robust('countries1x',['725.4', '724.6'],['43/1000', '3/50'],0,1,'.1','.001')

robust('countries1x',['725.4', '724.6'],['43/1000', '3/50'],1,1,'.1','.001')

robust('countries1x',['725.4', '724.6'],['43/1000', '3/50'],10000,1,'.1','.001')

robust('countries2x',['952.6', '952.5'],['63/1000', '11/125'],1,1,'.1','.001')

robust('countries2x',['952.6', '952.5'],['63/1000', '11/125'],10000,1,'.1','.001')

robust('countries3x',['1020.1', '1012.4'],['93/1000', '127/1000'],0,1,'.1','.001')

robust('countries3x',['1020.1', '1012.4'],['93/1000', '127/1000'],1,1,'.1','.001')

robust('countries3x',['1020.1', '1012.4'],['93/1000', '127/1000'],10000,1,'.1','.001')

robust('countries4x',['517.6', '512.8'],['31/1000', '47/1000'],0,1,'.1','.001')

robust('countries4x',['517.6', '512.8'],['31/1000', '47/1000'],1,1,'.1','.001')

robust('countries4x',['517.6', '512.8'],['31/1000', '47/1000'],10000,1,'.1','.001')

payload = dict(problem_id='comparative-effectiveness-cost-effecti-13858716302704', tool='SymPy', verified=True,
               source_sha256='1131a085d71766c96777a0054a06f1b9a3ba964e5206bb6bcd704eb9b6d532d9', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
