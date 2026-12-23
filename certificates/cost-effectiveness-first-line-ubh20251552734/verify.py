# PMC12162963 · Survival distributions, adverse event disutilities, Table 1 and 3, Scenario analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC12162963/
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

envelope('case0x',[15451, 23902],['.74', '1.01'],[['0', '31300'], ['31300', None]],[('37765/3', 0), (37765, 1)])

envelope('case1x',['21950.94', '32466.87'],['.74', '1.01'],[['0', '350531/9'], ['350531/9', None]],[('37765/3', 0), (37765, 0)])

envelope('case2x',['21357.86', '29537.77'],['.74', '1.01'],[['0', '817991/27'], ['817991/27', None]],[('37765/3', 0), (37765, 1)])


for i,(c,j) in enumerate([('8450.91','31072.79'),('10515.93','38665.59'),('8179.91','30076.37')]):
    check('implied QALY '+str(i),int(bool(R('.271')<R(c)/R(j)<R('.273'))),1)
check('change of incremental imaging cost',R('10515.93')-R('8450.91'),R('2065.02'))
check('imported second line incremental change',R('8179.91')-R('8450.91'),-271)

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('case0x',[15451, 23902],['.74', '1.01'],'37765/3',0,1,'.01')

robust('case0x',[15451, 23902],['.74', '1.01'],37765,1,1,'.01')

robust('case1x',['21950.94', '32466.87'],['.74', '1.01'],'37765/3',0,1,'.01')

robust('case2x',['21357.86', '29537.77'],['.74', '1.01'],'37765/3',0,1,'.01')

robust('case2x',['21357.86', '29537.77'],['.74', '1.01'],37765,1,1,'.01')

payload = dict(problem_id='cost-effectiveness-first-line-ubh20251552734', tool='SymPy', verified=True,
               source_sha256='7524437515344a9933b06d83e3ce5f86c08e3a5017db47bcf967e90b6c03cacd', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
