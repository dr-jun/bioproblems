# PMC10500382 · Cost-effectiveness analysis, Tables 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10500382/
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

envelope('ret0x',[241070, 304700, 308700],['8.32', '11.55', '11.52'],[['0', '6363000/323'], ['6363000/323', None], None],[(100000, 1)])

envelope('ret1x',[241070, 293730, 293040],['8.33', '11.55', '11.52'],[['0', '5197000/319'], ['23000', None], ['5197000/319', '23000']],[(100000, 1)])

envelope('ret2x',[241070, 338480, 358280],['8.33', '12.07', '12.28'],[['0', '286500/11'], ['286500/11', '660000/7'], ['660000/7', None]],[(100000, 2)])

for lab,d,g,expect in [('base',4000,-3,-7000),('price',-690,-3,-2310),('retention',19800,21,1200)]:
    check('relative NMB '+lab,1000*g-d,expect)
check('reported incremental effect retention scenario',100000*R('.20')-19800,200)
check('retention decision from published ICER',100000-97840,2160)
check('baseline event rate gap',R('6.42')-R('6.27'),R('.15'))

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('ret0x',[241070, 304700, 308700],['8.32', '11.55', '11.52'],100000,1,10,'.01')

robust('ret1x',[241070, 293730, 293040],['8.33', '11.55', '11.52'],100000,1,10,'.01')

robust('ret2x',[241070, 338480, 358280],['8.33', '12.07', '12.28'],100000,2,10,'.01')

payload = dict(problem_id='economic-evaluation-extended-release-kopen202329583', tool='SymPy', verified=True,
               source_sha256='0039738833cddb459d93e6a8b977fe31dd7eff08e25911591e3e03a1c8ce94d6', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
