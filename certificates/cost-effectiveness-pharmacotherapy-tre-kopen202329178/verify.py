# PMC10472196 · Statistical Analysis, Table 2, eMethods in Supplement 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10472196/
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

envelope('months',[5052, 20828, 7082, 7212, 21610],['.714', '.718', '.719', '.721', '.726'],[['0', '2160000/7'], None, None, ['2160000/7', '2879600'], ['2879600', None]],[(100000, 0)])

envelope('two',[9043, 34665, 11860, 11641, 37287],['1.298', '1.307', '1.312', '1.316', '1.332'],[['0', '433000/3'], None, None, ['433000/3', '1602875'], ['1602875', None]],[(100000, 0)])

envelope('five',[21732, 74769, 26404, 25086, 84064],['3.068', '3.100', '3.117', '3.127', '3.181'],[['0', '3354000/59'], None, None, ['3354000/59', '29489000/27'], ['29489000/27', None]],[(100000, 3)])

for t,a,b in [('13mo',317010,3029080),('2yr',138045,1598963),('5yr',56876,1094349)]:
    check(t+' reported frontier',int(a<=100000<b),int(t=='5yr'))
check('mixture saving',7082-R(2*5052+5*7212,7),R(3410,7))

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('months',[5052, 20828, 7082, 7212, 21610],['.714', '.718', '.719', '.721', '.726'],100000,0,1,'.001')

robust('two',[9043, 34665, 11860, 11641, 37287],['1.298', '1.307', '1.312', '1.316', '1.332'],100000,0,1,'.001')

robust('five',[21732, 74769, 26404, 25086, 84064],['3.068', '3.100', '3.117', '3.127', '3.181'],100000,3,1,'.001')

payload = dict(problem_id='cost-effectiveness-pharmacotherapy-tre-kopen202329178', tool='SymPy', verified=True,
               source_sha256='c3faa478cbae5af7d1d2d6b23fc44e5398d3dacb35345d165dbaa494a817d247', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
