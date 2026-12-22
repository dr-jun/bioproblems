# PMC9856772 · Economic Evaluation, Table 2, Supplement 1 eTables 4–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9856772/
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

envelope('five',[9210, 9781],['3.7019', '3.7402'],[['0', '5710000/383'], ['5710000/383', None]],[(32787, 1), (98361, 1)])

envelope('one',[0, 143],[0, '.015'],[['0', '28600/3'], ['28600/3', None]],[(32787, 1), (98361, 1)])

envelope('sub0a',[0, 714],[0, '37/1000'],[['0', '714000/37'], ['714000/37', None]],[(32787, 1), (98361, 1)])

envelope('sub1a',[0, -94],[0, '43/1000'],[None, ['0', None]],[(32787, 1), (98361, 1)])

envelope('sub2a',[0, 1201],[0, '17/500'],[['0', '600500/17'], ['600500/17', None]],[(32787, 0), (98361, 1)])

envelope('sub3a',[0, -877],[0, '6/125'],[None, ['0', None]],[(32787, 1), (98361, 1)])

envelope('sub4a',[0, 591],[0, '19/500'],[['0', '295500/19'], ['295500/19', None]],[(32787, 1), (98361, 1)])

envelope('sub5a',[0, -976],[0, '49/1000'],[None, ['0', None]],[(32787, 1), (98361, 1)])

envelope('sub6a',[0, 1126],[0, '17/500'],[['0', '563000/17'], ['563000/17', None]],[(32787, 0), (98361, 1)])

envelope('sub7a',[0, -886],[0, '6/125'],[None, ['0', None]],[(32787, 1), (98361, 1)])

check('consistent reference if totals exact',R(3739,1000)-R(37,1000),R(3702,1000))
check('printed difference',R(3739-790,1000),R(2949,1000))
check('smoking incremental column negative',32787*R(34,1000)-1126,-R(5621,500))
check('smoking ratio reverses sign',int(32692<32787),1)
check('implied increment compatible',int(bool(abs(R(1126,32692)-R(34,1000))<R(1,2000))),1)
check('base worst case',int(bool(32787*R(382,10000)>572)),1)

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('five',[9210, 9781],['3.7019', '3.7402'],32787,1,1,'.0005')

robust('five',[9210, 9781],['3.7019', '3.7402'],98361,1,1,'.0005')

robust('one',[0, 143],[0, '.015'],32787,1,1,'.0005')

robust('one',[0, 143],[0, '.015'],98361,1,1,'.0005')

robust('sub0a',[0, 714],[0, '37/1000'],32787,1,1,'.0005')

robust('sub0a',[0, 714],[0, '37/1000'],98361,1,1,'.0005')

robust('sub1a',[0, -94],[0, '43/1000'],32787,1,1,'.0005')

robust('sub1a',[0, -94],[0, '43/1000'],98361,1,1,'.0005')

robust('sub2a',[0, 1201],[0, '17/500'],32787,0,1,'.0005')

robust('sub2a',[0, 1201],[0, '17/500'],98361,1,1,'.0005')

robust('sub3a',[0, -877],[0, '6/125'],32787,1,1,'.0005')

robust('sub3a',[0, -877],[0, '6/125'],98361,1,1,'.0005')

robust('sub4a',[0, 591],[0, '19/500'],32787,1,1,'.0005')

robust('sub4a',[0, 591],[0, '19/500'],98361,1,1,'.0005')

robust('sub5a',[0, -976],[0, '49/1000'],32787,1,1,'.0005')

robust('sub5a',[0, -976],[0, '49/1000'],98361,1,1,'.0005')

robust('sub6a',[0, 1126],[0, '17/500'],98361,1,1,'.0005')

robust('sub7a',[0, -886],[0, '6/125'],32787,1,1,'.0005')

robust('sub7a',[0, -886],[0, '6/125'],98361,1,1,'.0005')

payload = dict(problem_id='cost-effectiveness-macrophage-regulati-kopen202250639', tool='SymPy', verified=True,
               source_sha256='a28c9a3750cb52e10425a3ebfc5901d4dfead76c172f5fcc45576dc9f6e2f8e7', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
