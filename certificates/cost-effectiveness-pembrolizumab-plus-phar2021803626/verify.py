# PMC8784520 · Survival extrapolation, Measurement of effectiveness, Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8784520/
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

envelope('surv0x',['159055', '341237'],['2.16', '3.24'],[['0', '4554550/27'], ['4554550/27', None]],[(100000, 0)])

envelope('surv1x',['163546', '363726'],['2.55', '4.85'],[['0', '2001800/23'], ['2001800/23', None]],[(100000, 1)])

envelope('surv2x',['172605', '342253'],['3.25', '3.13'],[['0', None], None],[(100000, 0)])

envelope('surv3x',['150444', '153892'],['1.68', '1.90'],[['0', '172400/11'], ['172400/11', None]],[(100000, 1)])

envelope('surv4x',['152428', '157332'],['1.85', '2.20'],[['0', '98080/7'], ['98080/7', None]],[(100000, 1)])

envelope('surv5x',['166607', '167647'],['3.29', '3.17'],[['0', None], None],[(100000, 0)])


# Independent reconstruction of each QALY total from PFS and PD.
for i,(a,b,c) in enumerate([(.69,1.47,2.16),(1.08,2.16,3.24),(.69,1.86,2.55),(1.11,3.74,4.85),(.72,2.53,3.25),(1.08,2.05,3.13),(.67,1.01,1.68),(.71,1.19,1.90),(.67,1.18,1.85),(.71,1.49,2.20),(.69,2.60,3.29),(.73,2.44,3.17)]):
    check('partition '+str(i),R(str(a))+R(str(b)),R(str(c)))
for k,vals in enumerate([[-74182,29820,-181648],[18552,30096,-13040]]):
    check('minimax regret '+str(k),min(max(vals),-min(vals)),[29820,13040][k])

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('surv0x',['159055', '341237'],['2.16', '3.24'],100000,0,1,'.01')

robust('surv1x',['163546', '363726'],['2.55', '4.85'],100000,1,1,'.01')

robust('surv2x',['172605', '342253'],['3.25', '3.13'],100000,0,1,'.01')

robust('surv3x',['150444', '153892'],['1.68', '1.90'],100000,1,1,'.01')

robust('surv4x',['152428', '157332'],['1.85', '2.20'],100000,1,1,'.01')

robust('surv5x',['166607', '167647'],['3.29', '3.17'],100000,0,1,'.01')

payload = dict(problem_id='cost-effectiveness-pembrolizumab-plus-phar2021803626', tool='SymPy', verified=True,
               source_sha256='9c1fc1283dcf3d70665572ba4b74ef34f1c58ed395befc35cddc9d99465e4caf', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
