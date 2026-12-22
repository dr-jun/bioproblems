# PMC10657759 · Economic analysis, Tables 2–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10657759/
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

envelope('initial',['16687.15', '26450.77'],['.89', '1.35'],[['0', '488181/23'], ['488181/23', None]],[('19126.5', 0), (38253, 1)])


# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('initial',['16687.15', '26450.77'],['.89', '1.35'],'19126.5',0,'.01','.01')

robust('initial',['16687.15', '26450.77'],['.89', '1.35'],38253,1,'.01','.01')

ratios=list(map(R,['21126.44', '16988.55', '20662.67', '13368.01', '17935.24', '23222.93', '18276.94', '19391.89', '20662.67', '18276.94', '18633.01', '18276.94', '19796.68', '13906.40', '18276.94', '19391.89', '16696.79', '20662.67', '13036.34', '18633.01', '19004.34']))
prices=list(map(R,['19495.48', '17928.86', '16362.25', '14795.63', '13229.02', '12445.71', '11662.40']))
check('high ceiling subgroup count',sum(int(bool(x<38253)) for x in ratios),21)
check('lower ceiling subgroup count',sum(int(bool(x<R('19126.5'))) for x in ratios),13)
check('low ceiling price scenarios',sum(int(bool(x<R('19126.5'))) for x in prices),6)
check('one GDP price scenarios',sum(int(bool(x<12751)) for x in prices),2)
q=R('9763.62')/R('21062.09')
check('implied QALYs consistent with rounding',int(bool(R('.455')<q<R('.465'))),1)

payload = dict(problem_id='cost-effectiveness-tislelizumab-plus-147rmhps436750', tool='SymPy', verified=True,
               source_sha256='0101a5b9af70a7883b4786873ed67bc046e42310a5fce7f61b7c9310e3025e7c', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
