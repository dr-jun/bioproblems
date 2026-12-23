# PMC8217385 · Utility equation, cost-effectiveness analysis, Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8217385/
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

envelope('arms0x',['52521.01', '66172.98'],['8.818586', '8.966883'],[['0', '13651970000/148297'], ['13651970000/148297', None]],[(10316, 0), (30950, 0)])

envelope('arms1x',['35109.58', '47437.70'],['8.666598', '8.785101'],[['0', '1761160000/16929'], ['1761160000/16929', None]],[(10316, 0), (30950, 0)])

envelope('arms2x',['47856.98', '61759.02'],['8.884292', '9.043921'],[['0', '13902040000/159629'], ['13902040000/159629', None]],[(10316, 0), (30950, 0)])

envelope('arms3x',['52521.01', '66172.98', '35109.58', '47437.70', '47856.98', '61759.02'],['8.818586', '8.966883', '8.666598', '8.785101', '8.884292', '9.043921'],[None, None, ['0', '6373700000/108847'], None, ['6373700000/108847', '13902040000/159629'], ['13902040000/159629', None]],[(10316, 2), (30950, 2)])


for j,(cost,q,t,cq,ct) in enumerate([('13651.97','.148297','.09761','92058.30192','139862.4116'),('12328.12','.118503','.05785','104032.1342','213104.9265'),('13902.04','.159629','.10895','87089.68922','127600.1836')]):
    check('QALY ratio display '+str(j),int(bool(abs(R(cost)/R(q)-R(cq))<R('.001'))),1)
    check('life-year ratio display '+str(j),int(bool(abs(R(cost)/R(t)-R(ct))<R('.001'))),1)
    check('minimum gain '+str(j),int(bool(R(cost)-R(q)*30950>8000)),1)

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('arms0x',['52521.01', '66172.98'],['8.818586', '8.966883'],10316,0,'.01','.000001')

robust('arms0x',['52521.01', '66172.98'],['8.818586', '8.966883'],30950,0,'.01','.000001')

robust('arms1x',['35109.58', '47437.70'],['8.666598', '8.785101'],10316,0,'.01','.000001')

robust('arms1x',['35109.58', '47437.70'],['8.666598', '8.785101'],30950,0,'.01','.000001')

robust('arms2x',['47856.98', '61759.02'],['8.884292', '9.043921'],10316,0,'.01','.000001')

robust('arms2x',['47856.98', '61759.02'],['8.884292', '9.043921'],30950,0,'.01','.000001')

robust('arms3x',['52521.01', '66172.98', '35109.58', '47437.70', '47856.98', '61759.02'],['8.818586', '8.966883', '8.666598', '8.785101', '8.884292', '9.043921'],10316,2,'.01','.000001')

robust('arms3x',['52521.01', '66172.98', '35109.58', '47437.70', '47856.98', '61759.02'],['8.818586', '8.966883', '8.666598', '8.785101', '8.884292', '9.043921'],30950,2,'.01','.000001')

payload = dict(problem_id='cost-effectiveness-triple-therapy-40744021003004', tool='SymPy', verified=True,
               source_sha256='3f3052166c17e64b624692c202a84c1cf60235ee6eb61c9dd184b7e0a4a3e51e', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
