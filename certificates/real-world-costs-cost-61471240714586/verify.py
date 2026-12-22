# PMC4148552 · Cost-effectiveness, Tables 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4148552/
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

envelope('year0a',[61394, 76815],['54/25', '57/25'],[['0', '385525/3'], ['385525/3', None]],[(50000, 0), (100000, 0)])

envelope('year1a',[61860, 72121],['237/100', '251/100'],[['0', '513050/7'], ['513050/7', None]],[(50000, 0), (100000, 1)])

envelope('year2a',[62328, 82149],['99/50', '51/25'],[['0', '330350'], ['330350', None]],[(50000, 0), (100000, 0)])

envelope('year3a',[50381, 80456],['31/20', '89/50'],[['0', '3007500/23'], ['3007500/23', None]],[(50000, 0), (100000, 0)])

envelope('year4a',[68995, 85293],['159/50', '86/25'],[['0', '814900/13'], ['814900/13', None]],[(50000, 0), (100000, 1)])

envelope('year5a',[68281, 77453],['18/5', '97/25'],[['0', '229300/7'], ['229300/7', None]],[(50000, 1), (100000, 1)])

envelope('year6a',[72006, 90818],['279/100', '151/50'],[['0', '1881200/23'], ['1881200/23', None]],[(50000, 0), (100000, 1)])

envelope('year7a',[54114, 94131],['21/10', '123/50'],[['0', '333475/3'], ['333475/3', None]],[(50000, 0), (100000, 0)])

for j,(a,b,c,d,u) in enumerate([
([45089,10890,5415,4052,3549],[63266,7733,5816,4343,4135],61394,76815,(68995,85293)),
([44401,12249,5211,3633,2787],[60007,7031,5084,2825,2507],61860,72121,(68281,77453)),
([46488,9678,6161,4926,4752],[67364,8532,6254,4894,3774],62328,82149,(72006,90818)),
([41490,6902,1988,1699,2034],[64310,8465,7681,8142,5533],50381,80456,(54114,94131))]):
    for idx,(total,reported) in enumerate([(sum(a[:3]),c),(sum(b[:3]),d),(sum(a),u[0]),(sum(b),u[1])]):
        check('annual rounding '+str((j,idx)),int(abs(total-reported)<=3),1)
for j,(c,e,r) in enumerate(zip([15421,10261,19822,30075,16298,9172,18812,40017],[11,14,7,23,26,29,23,36],[134136,73037,302881,128766,61984,31789,80601,110071])):
    check('implied LY rounds '+str(j),int(bool(abs(R(c,r)-R(e,100))<=R(1,200))),1)

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('year0a',[61394, 76815],['54/25', '57/25'],50000,0,1,'.01')

robust('year0a',[61394, 76815],['54/25', '57/25'],100000,0,1,'.01')

robust('year1a',[61860, 72121],['237/100', '251/100'],50000,0,1,'.01')

robust('year1a',[61860, 72121],['237/100', '251/100'],100000,1,1,'.01')

robust('year2a',[62328, 82149],['99/50', '51/25'],50000,0,1,'.01')

robust('year2a',[62328, 82149],['99/50', '51/25'],100000,0,1,'.01')

robust('year3a',[50381, 80456],['31/20', '89/50'],50000,0,1,'.01')

robust('year3a',[50381, 80456],['31/20', '89/50'],100000,0,1,'.01')

robust('year4a',[68995, 85293],['159/50', '86/25'],50000,0,1,'.01')

robust('year4a',[68995, 85293],['159/50', '86/25'],100000,1,1,'.01')

robust('year5a',[68281, 77453],['18/5', '97/25'],50000,1,1,'.01')

robust('year5a',[68281, 77453],['18/5', '97/25'],100000,1,1,'.01')

robust('year6a',[72006, 90818],['279/100', '151/50'],50000,0,1,'.01')

robust('year6a',[72006, 90818],['279/100', '151/50'],100000,1,1,'.01')

robust('year7a',[54114, 94131],['21/10', '123/50'],50000,0,1,'.01')

robust('year7a',[54114, 94131],['21/10', '123/50'],100000,0,1,'.01')

payload = dict(problem_id='real-world-costs-cost-61471240714586', tool='SymPy', verified=True,
               source_sha256='4bd75e1a857672fd256da4321df861f43ec18aec17987b30d4df488a853a98fa', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
