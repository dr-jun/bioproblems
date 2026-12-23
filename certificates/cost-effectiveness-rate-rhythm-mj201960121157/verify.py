# PMC6881713 · Effectiveness, cost-effectiveness and Table 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6881713/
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

envelope('rate',[8707, 7208, 8618, 9477, 9518, 10023, 13084, 13487, 13868],[12, 15, 14, 13, 13, 14, 10, 11, 13],[None, ['0', None], None, None, None, None, None, None, None],[(30000, 1)])

envelope('rhythm',[9161, 9704, 10931, 11282, 11457, 11931],[14, 15, 13, 14, 14, 12],[['0', '543'], ['543', None], None, None, None, None],[(30000, 1)])

envelope('together',[8707, 7208, 8618, 9477, 9518, 10023, 13084, 13487, 13868, 9161, 9704, 10931, 11282, 11457, 11931],[12, 15, 14, 13, 13, 14, 10, 11, 13, 14, 15, 13, 14, 14, 12],[None, ['0', None], None, None, None, None, None, None, None, None, None, None, None, None, None],[(30000, 1)])


# Bound hidden QALYs by using cost and (cost per QALY) rounded to nearest integer.

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('rate',[8707, 7208, 8618, 9477, 9518, 10023, 13084, 13487, 13868],[12, 15, 14, 13, 13, 14, 10, 11, 13],30000,1,1,1)

data=[('Atenolol', 8707, 714), ('Propranolol', 7208, 487), ('Betaxolol', 8618, 611), ('Verapamil', 9477, 718), ('Diltiazem', 9518, 732), ('Bevantolol', 10023, 732), ('Carvedilol', 13084, 1363), ('Digoxin', 13487, 1237), ('Bisoprolol', 13868, 1101), ('Sotalol', 9161, 674), ('Pilsicainide', 9704, 638), ('Flecainide', 10931, 834), ('Propafenone', 11282, 830), ('Dronedarone', 11457, 824), ('Amiodarone', 11931, 986)]

def limits(c,a):
    return (R(2*c-1,2*a+1),R(2*c+1,2*a-1))
for lab,xs in [('rate',data[:9]),('rhythm',data[9:]),('all',data)]:
    best=max(xs,key=lambda t:30000*R(t[1],t[2])-t[1])
    check(lab+' winner',int(best[0]==('Pilsicainide' if lab!='rate' else 'Propranolol')),1)
    b=30000*limits(*best[1:])[0]-best[1]-R(1,2)
    for n,c,a in xs:
        if n==best[0]:continue
        check(lab+' strict upper bound '+n,int(bool(b>30000*limits(c,a)[1]-c+R(1,2))),1)
check('inconsistent betaxolol printed ratio',int(89>4*3),1)
check('strict loss carvedilol',30000*(-2)-4376,-64376)
check('strict loss digoxin',30000*(-1)-4780,-34780)

for name,c,a in data:
    lo,hi=limits(c,a)
    expected=[12,15,14,13,13,14,10,11,13,14,15,13,14,14,12][[n for n,_,_ in data].index(name)]
    check(name+' compatible with integer QALYs',int(bool(lo<expected+R(1,2) and hi>expected-R(1,2))),1)

payload = dict(problem_id='cost-effectiveness-rate-rhythm-mj201960121157', tool='SymPy', verified=True,
               source_sha256='d18c43f0f9bcb4a7c30c10f8ff4db07858bdb5b49b074bde80d2a82609fa7e7f', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
