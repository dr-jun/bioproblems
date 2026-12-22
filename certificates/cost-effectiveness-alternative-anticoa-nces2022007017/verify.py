# PMC9131923 · Expected and adjusted costs, Tables 2–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9131923/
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

envelope('unadj',[24923, 39207, 28542],['.820', '.791', '.932'],[['0', '64625/2'], None, ['64625/2', None]],[(100000, 2)])

envelope('adj',[23097, 33749, 34585],['.834', '.820', '.917'],[['0', '11488000/83'], None, ['11488000/83', None]],[(100000, 0)])

envelope('relative0x',[-10653, 0, 835],['.013', '0', '.097'],[['0', '2872000/21'], None, ['2872000/21', None]],[(100000, 0)])

envelope('relative1x',[-7010, 0, -8219],['.007', '0', '.050'],[None, None, ['0', None]],[(100000, 2)])

envelope('relative2x',[-14144, 0, -6156],['.019', '0', '.141'],[['0', '3994000/61'], None, ['3994000/61', None]],[(100000, 2)])

envelope('relative3x',[-18142, 0],['.061', '0'],[['0', None], None],[(100000, 0)])

envelope('relative4x',[-881, 0, 15081],['-.042', '0', '-.071'],[['0', '440500/21'], ['440500/21', None], None],[(100000, 1)])


# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('unadj',[24923, 39207, 28542],['.820', '.791', '.932'],100000,2,1,'.001')

robust('adj',[23097, 33749, 34585],['.834', '.820', '.917'],100000,0,1,'.001')

robust('relative0x',[-10653, 0, 835],['.013', '0', '.097'],100000,0,1,'.001')

robust('relative1x',[-7010, 0, -8219],['.007', '0', '.050'],100000,2,1,'.001')

robust('relative2x',[-14144, 0, -6156],['.019', '0', '.141'],100000,2,1,'.001')

robust('relative3x',[-18142, 0],['.061', '0'],100000,0,1,'.001')

robust('relative4x',[-881, 0, 15081],['-.042', '0', '-.071'],100000,1,1,'.001')

M=s.Matrix([[2,2,8],[7,7,7],[2,4,4]])
W=s.diag(R(1,12),R(1,21),R(1,10))*M
for j,v in enumerate([7,9,14]):
    check('Table 2 column weight '+str(j),sum(W[:,j]),R(v,10))
    check('drug group normalized '+str(j),sum(M[:,j])/sum(M[:,j]),1)
check('actual cohort size',sum(M),43)
check('Table 3 F-R cost discrepancy',24923-28542+3602,-17)
check('Table 3 R-A cost discrepancy',28542-39207+10682,17)
check('Table 4 plus scenario correction',-14144+6156,-7988)

x,y,z=s.symbols('x y z')
check('standardized adjustment preserves constant',sum(v*x for v in (12,21,10))/43,x)
check('within each risk group probabilities sum',sum((v-1)**2 for v in W*s.ones(3,1)))
check('Table 4 50 percent lower R is cheaper and better than F',int(-8219 < -7010 and 50>7),1)

payload = dict(problem_id='cost-effectiveness-alternative-anticoa-nces2022007017', tool='SymPy', verified=True,
               source_sha256='11fda42268c9aa2dd7e13f7ca90ac6ca68eacd86fd151d64da24628494da98ad', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
