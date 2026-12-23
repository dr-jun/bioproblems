# PMC11696104 · Transition probabilities, ICER equation and Table 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11696104/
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

envelope('lifetime',[530282, 600489, 577313, 599537],['3.50', '3.83', '3.88', '3.91'],[['0', '2351550/19'], None, ['2351550/19', '740800'], ['740800', None]],[(160000, 2)])


t=s.symbols('t')
f=lambda t:-7*t**3+130*t**2+1710*t+460
check('annual probability change',s.expand(f(t+1)-f(t)),-21*t*t+239*t+1833)
check('integer maximum',max(range(29),key=f),17)
check('negative year 28',f(28),-3404)
check('last nonnegative integer',f(27),3619)
for i,(c,dc,e,b) in enumerate([(600489,70207,33,213389),(577313,47031,38,124938),(599537,69254,41,169405)]):
    check('increment residual '+str(i),c-530282-dc,int(i==2))
    check('point ICER implied effectiveness '+str(i),int(bool(abs(R(dc,b)-R(e,100))<R('.005'))),1)

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('lifetime',[530282, 600489, 577313, 599537],['3.50', '3.83', '3.88', '3.91'],160000,2,1,'.01')
for i,(c,life,ratio) in enumerate([(70207,42,158309),(47031,48,117296),(69254,52,136685)]):
    check('LY rounding exclusion '+str(i),int(bool(abs(c-ratio*R(life,100))>R('1.5')+ratio*R('.01'))),1)
for i,costs in enumerate([(184609,93175,155232,97265),(61586,261987,98899,148276,91326),(71335,282717,86839,129056,78702),(75405,284467,93391,137596,84082)]):
    check('line-item subtotal discrepancy '+str(i),sum(costs)-[530282,600489,577313,599537][i],[-1,61585,71336,75404][i])
for i,inc in enumerate([70207+61586,47031+71335,69255+75405]):
    check('if separate drug costs must be added '+str(i),int(bool(inc>160000*R([34,39,42][i],100))),1)

payload = dict(problem_id='cost-utility-adding-sglt2-41598024817477', tool='SymPy', verified=True,
               source_sha256='3cbf685e3df341329a3e11de7c1d67294c89752e6296d1776f5c275b9f6811a5', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
