# PMC11557786 · Model structure, ICER definition, Tables 5–6 and scenario analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC11557786/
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

envelope('moderate',[747515, 758967],['.772', '.786'],[['0', '818000'], ['818000', None]],[(5000000, 1)])

envelope('allCase',[457410, 561245],['.765', '.833'],[['0', '25958750/17'], ['25958750/17', None]],[(5000000, 1)])

envelope('details',[448346, 550303],['.765', '.833'],[['0', '25489250/17'], ['25489250/17', None]],[(5000000, 1)])

envelope('parts',[622021, 634926],['.772', '.786'],[['0', '6452500/7'], ['6452500/7', None]],[(5000000, 1)])

envelope('partsAll',[329340, 449800],['.765', '.833'],[['0', '30115000/17'], ['30115000/17', None]],[(5000000, 1)])


for i,(drug,care,extra,total,gap) in enumerate([(510886,124040,0,758967,124041),(485476,125494,11051,747515,125494),(338354,111446,0,561245,111445),(189988,127844,11508,457410,128070)]):
    check('unassigned amount '+str(i),total-drug-care-extra,gap)
check('acquisition aggregate',12553+62332+160277+275724,510886)
check('five year and three-state bound',max(677832,4192646,1389374,4048435),4192646)
for c,q,k in [(11452,'.014',827054),(103835,'.068',1518657)]:
    check('implied utility '+q,int(bool(abs(R(c,k)-R(q))<R('.0005'))),1)

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('moderate',[747515, 758967],['.772', '.786'],5000000,1,1,'.001')

robust('allCase',[457410, 561245],['.765', '.833'],5000000,1,1,'.001')

robust('details',[448346, 550303],['.765', '.833'],5000000,1,1,'.001')

robust('parts',[622021, 634926],['.772', '.786'],5000000,1,1,'.001')

robust('partsAll',[329340, 449800],['.765', '.833'],5000000,1,1,'.001')

payload = dict(problem_id='cost-effectiveness-difamilast-treatmen-13555024013002', tool='SymPy', verified=True,
               source_sha256='70598970f1be2d8546e28e935cf88aaa9ca5f322a39778a3f498e7a05933aa00', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
