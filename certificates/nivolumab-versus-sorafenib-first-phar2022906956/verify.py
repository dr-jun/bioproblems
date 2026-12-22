# PMC9343987 · Cost-effectiveness Analysis, Tables 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9343987/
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

envelope('base',[320536, 390298],['1.27', '1.59'],[['0', '872025/4'], ['872025/4', None]],[(150000, 0)])

envelope('sub1a',[0, 69762],[0, '0.316'],[['0', '17440500/79'], ['17440500/79', None]],[(150000, 0)])

envelope('sub2a',[0, 22805],[0, '0.123'],[['0', '22805000/123'], ['22805000/123', None]],[(150000, 0)])

envelope('sub4a',[0, -71081],[0, '-0.327'],[['71081000/327', None], ['0', '71081000/327']],[(150000, 1)])

envelope('sub5a',[0, 37651],[0, '0.186'],[['0', '18825500/93'], ['18825500/93', None]],[(150000, 0)])

envelope('sub7a',[0, 268861],[0, '1.163'],[['0', '268861000/1163'], ['268861000/1163', None]],[(150000, 0)])

envelope('sub8a',[0, -83919],[0, '-0.328'],[['10489875/41', None], ['0', '10489875/41']],[(150000, 1)])

envelope('sub9a',[0, 80309],[0, '0.366'],[['0', '40154500/183'], ['40154500/183', None]],[(150000, 0)])

envelope('sub11a',[0, 33831],[0, '0.170'],[['0', '3383100/17'], ['3383100/17', None]],[(150000, 0)])

envelope('sub12a',[0, 75648],[0, '0.347'],[['0', '75648000/347'], ['75648000/347', None]],[(150000, 0)])

envelope('sub14a',[0, 115754],[0, '0.516'],[['0', '28938500/129'], ['28938500/129', None]],[(150000, 0)])

envelope('sub15a',[0, 85065],[0, '0.386'],[['0', '42532500/193'], ['42532500/193', None]],[(150000, 0)])

envelope('sub16a',[0, 12396],[0, '0.079'],[['0', '12396000/79'], ['12396000/79', None]],[(150000, 0)])

envelope('sub18a',[0, -99934],[0, '-0.449'],[['99934000/449', None], ['0', '99934000/449']],[(150000, 1)])

envelope('sub19a',[0, 41657],[0, '0.149'],[['0', '41657000/149'], ['41657000/149', None]],[(150000, 0)])

envelope('sub21a',[0, 2562],[0, '0.038'],[['0', '1281000/19'], ['1281000/19', None]],[(150000, 1)])

envelope('sub22a',[0, 138456],[0, '0.612'],[['0', '3846000/17'], ['3846000/17', None]],[(150000, 0)])

envelope('sub24a',[0, 71081],[0, '0.327'],[['0', '71081000/327'], ['71081000/327', None]],[(150000, 0)])

envelope('sub25a',[0, 53703],[0, '0.254'],[['0', '26851500/127'], ['26851500/127', None]],[(150000, 0)])

check('components',67184+2578,69762)
check('inferred QALY',R(69762-22362,150000),R(316,1000))
check('net health',-R(22362,150000),-R(3727,25000))
check('subgroups positive',sum(150*q>c for c,q in zip([69762,22805,-71081,37651,268861,-83919,80309,33831,75648,115754,85065,12396,-99934,41657,2562,138456,71081,53703],[316,123,-327,186,1163,-328,366,170,347,516,386,79,-449,149,38,612,327,254])),4)

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('base',[320536, 390298],['1.27', '1.59'],150000,0,1,'.01')

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('sub1a',[0, 69762],[0, '0.316'],150000,0,1,'.0005')

robust('sub2a',[0, 22805],[0, '0.123'],150000,0,1,'.0005')

robust('sub4a',[0, -71081],[0, '-0.327'],150000,1,1,'.0005')

robust('sub5a',[0, 37651],[0, '0.186'],150000,0,1,'.0005')

robust('sub7a',[0, 268861],[0, '1.163'],150000,0,1,'.0005')

robust('sub8a',[0, -83919],[0, '-0.328'],150000,1,1,'.0005')

robust('sub9a',[0, 80309],[0, '0.366'],150000,0,1,'.0005')

robust('sub11a',[0, 33831],[0, '0.170'],150000,0,1,'.0005')

robust('sub12a',[0, 75648],[0, '0.347'],150000,0,1,'.0005')

robust('sub14a',[0, 115754],[0, '0.516'],150000,0,1,'.0005')

robust('sub15a',[0, 85065],[0, '0.386'],150000,0,1,'.0005')

robust('sub16a',[0, 12396],[0, '0.079'],150000,0,1,'.0005')

robust('sub18a',[0, -99934],[0, '-0.449'],150000,1,1,'.0005')

robust('sub19a',[0, 41657],[0, '0.149'],150000,0,1,'.0005')

robust('sub21a',[0, 2562],[0, '0.038'],150000,1,1,'.0005')

robust('sub22a',[0, 138456],[0, '0.612'],150000,0,1,'.0005')

robust('sub24a',[0, 71081],[0, '0.327'],150000,0,1,'.0005')

robust('sub25a',[0, 53703],[0, '0.254'],150000,0,1,'.0005')

payload = dict(problem_id='nivolumab-versus-sorafenib-first-phar2022906956', tool='SymPy', verified=True,
               source_sha256='39c94c5686e2f0cb8ce0e1675a48ae9e78a94f5c5cd780c381c35ba2bd1845d6', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
