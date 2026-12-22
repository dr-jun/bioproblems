# PMC7786365 · Model structure and Base-Case Analysis, Table 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC7786365/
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

envelope('total',['33546.56', '37368.55'],['5.24', '5.66'],[['0', '382199/42'], ['382199/42', None]],[('31008.16', 1)])

envelope('remission',['19930.34', '18909.36'],['4.02', '4.19'],[None, ['0', None]],[('31008.16', 1)])

envelope('progress',['13616.22', '18459.19'],['1.22', '1.47'],[['0', '484297/25'], ['484297/25', None]],[('31008.16', 1)])

for label,total,first,second in [('GP cents',3736855,1890936,1845919),('TPF cents',3354656,1993034,1361622),('GP LY',810,551,259),('TPF LY',743,529,214),('GP QALY',566,419,147),('TPF QALY',524,402,122)]:
    check(label,first+second,total)
check('total LY ICER',s.floor(R(38219900,67)+R(1,2)),570446)
check('total ratio cents',s.floor(R(38219900,42)+R(1,2)),909998)
check('progression ratio cents',s.floor(R(48429700,25)+R(1,2)),1937188)

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('total',['33546.56', '37368.55'],['5.24', '5.66'],'31008.16',1,'.01','.01')

robust('remission',['19930.34', '18909.36'],['4.02', '4.19'],'31008.16',1,'.01','.01')

robust('progress',['13616.22', '18459.19'],['1.22', '1.47'],'31008.16',1,'.01','.01')

payload = dict(problem_id='real-world-cost-effectiveness-fonc2020594756', tool='SymPy', verified=True,
               source_sha256='abc0c967a251b6efe7446bb983332d265146aedb1b69e4a7fe4b791aa86b55f3', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
