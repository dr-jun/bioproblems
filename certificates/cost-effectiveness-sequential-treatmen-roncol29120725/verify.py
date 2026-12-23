# PMC9777106 · Multistate model, area under survival curves, Table 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9777106/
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

envelope('mut',[502045, 446766, 558168, 435702, 375736],['3.2', '2.4', '2.0', '2.4', '2.5'],[['1263090/7', None], None, None, None, ['0', '1263090/7']],[(100000, 4), (200000, 0)])

envelope('wild',[178726, 351590, 190322, 151475],['1.3', '1.6', '1.4', '1.1'],[None, ['806340', None], ['129490', '806340'], ['0', '129490']],[(100000, 3), (200000, 2)])


for j,(a,b,t) in enumerate([(156,323,479),(214,170,384),(97,257,354),(121,294,415),(214,189,403),(147,80,227),(213,53,266),(56,185,241),(41,163,204)]):
    check('time partition '+str(j),a+b,t)
check('wild extended dominance at same QALY',3*178726-151475-2*190322,4059)
check('break even after pruning',R(190322-151475,3)*10,129490)
check('inversion of consecutive slopes',136255-115960,20295)

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('mut',[502045, 446766, 558168, 435702, 375736],['3.2', '2.4', '2.0', '2.4', '2.5'],100000,4,1,'.1')

payload = dict(problem_id='cost-effectiveness-sequential-treatmen-roncol29120725', tool='SymPy', verified=True,
               source_sha256='80f307eaf6ad518ed4dfdf714b9e501b680b97e99a1c2e31e1a1e8f51a4fa3c5', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
