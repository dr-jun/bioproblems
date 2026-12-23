# PMC8217482 · Mortality and quality of life equations 1–2, Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8217482/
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

envelope('base',[69158, 95820],['9.61', '12.26'],[['0', '533240/53'], ['533240/53', None]],[(10316, 1), (16430, 1), (30950, 1)])


a,b=s.symbols('a b')
u=lambda x:R('.82')-R('.11')*x-R('.07')*x**2
check('quadratic utility contrast',u(a)-u(b),(b-a)*(11+7*(a+b))/100)
check('upper disability',u(3),R('-.14'))
check('relative mortality factor at 3',R('1.33')**3,R('2.352637'))
q=R(26662,10036)
check('implied increment',int(bool(R('2.655')<q<R('2.66'))),1)
check('consistent latent arm totals',int(bool(R('12.255')<R('9.606')+q<R('12.265'))),1)

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('base',[69158, 95820],['9.61', '12.26'],10316,1,1,'.01')

robust('base',[69158, 95820],['9.61', '12.26'],16430,1,1,'.01')

robust('base',[69158, 95820],['9.61', '12.26'],30950,1,1,'.01')

payload = dict(problem_id='cost-effectiveness-baricitinib-patient-4074402100308w', tool='SymPy', verified=True,
               source_sha256='c4407a7981cac73bf5bf571c72ed54a1108040262c6c0449fea9e126de3126cf', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
