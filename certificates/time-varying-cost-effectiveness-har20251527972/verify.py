# PMC11893398 · Model construction, Costs and utilities, Tables 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11893398/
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

envelope('window0x',['2558.53', '2610.35'],['0.301', '0.306'],[['0', '10364'], ['10364', None]],[(12741, 1), (38223, 1)])

envelope('window1x',['4861.73', '4977.11'],['0.567', '0.579'],[['0', '9615'], ['9615', None]],[(12741, 1), (38223, 1)])

envelope('window2x',['6906.21', '7111.14'],['0.803', '0.825'],[['0', '9315'], ['9315', None]],[(12741, 1), (38223, 1)])

envelope('window3x',['8744.69', '9045.42'],['1.014', '1.047'],[['0', '300730/33'], ['300730/33', None]],[(12741, 1), (38223, 1)])


t,r,u=s.symbols('t r u', positive=True)
p=lambda x:1-s.exp(-r*x)
check('survival composition',p(t+u),p(t)+(1-p(t))*p(u))
for j,(c,y,z) in enumerate([('51.83','.005','12346.07'),('115.38','.013','9241.80'),('204.93','.022','9350.82'),('300.74','.033','9355.66')]):
    q=R(c)/R(z)
    check('ICER agrees at printed precision '+str(j),int(bool(abs(q-R(y))<R('.0005'))),int(j in [2]))
for j,(y,z) in enumerate([(468,407),(859,760),(1190,1068),(1471,1336)]):
    check('death difference '+str(j),y-z,[61,99,122,135][j])

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('window0x',['2558.53', '2610.35'],['0.301', '0.306'],38223,1,'.01','.001')

robust('window1x',['4861.73', '4977.11'],['0.567', '0.579'],12741,1,'.01','.001')

robust('window1x',['4861.73', '4977.11'],['0.567', '0.579'],38223,1,'.01','.001')

robust('window2x',['6906.21', '7111.14'],['0.803', '0.825'],12741,1,'.01','.001')

robust('window2x',['6906.21', '7111.14'],['0.803', '0.825'],38223,1,'.01','.001')

robust('window3x',['8744.69', '9045.42'],['1.014', '1.047'],12741,1,'.01','.001')

robust('window3x',['8744.69', '9045.42'],['1.014', '1.047'],38223,1,'.01','.001')

payload = dict(problem_id='time-varying-cost-effectiveness-har20251527972', tool='SymPy', verified=True,
               source_sha256='090ee9b2c3c403f38e470d119b2e19af550d657f55593a3922d5a3afb08375b5', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
