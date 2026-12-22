# PMC10308729 · Base-case analysis, Table 2, supplementary eTable 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10308729/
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

envelope('all',[102433, 395470],['.4957', '.7297'],[['0', '48839500/39'], ['48839500/39', None]],[(150000, 0)])

envelope('noBM',[108453, 418402],['.5146', '.7779'],[['0', '3099490000/2633'], ['3099490000/2633', None]],[(150000, 0)])

envelope('scenario0a',[90083, 313206],['0.44', '0.58'],[['0', '11156150/7'], ['11156150/7', None]],[(150000, 0)])

envelope('scenario1a',[102030, 395933],['0.49', '0.73'],[['0', '7347575/6'], ['7347575/6', None]],[(150000, 0)])

envelope('scenario2a',[68482, 252807],['0.37', '0.52'],[['0', '3686500/3'], ['3686500/3', None]],[(150000, 0)])

envelope('scenario3a',[93339, 388153],['0.46', '0.72'],[['0', '1133900'], ['1133900', None]],[(150000, 0)])

envelope('scenario4a',[98871, 396396],['0.48', '0.73'],[['0', '1190100'], ['1190100', None]],[(150000, 0)])

envelope('scenario5a',[86466, 343591],['0.50', '0.73'],[['0', '25712500/23'], ['25712500/23', None]],[(150000, 0)])

envelope('scenario6a',[62215, 266728],['0.49', '0.73'],[['0', '1704275/2'], ['1704275/2', None]],[(150000, 0)])

envelope('scenario7a',[101978, 332035],['0.50', '0.73'],[['0', '23005700/23'], ['23005700/23', None]],[(150000, 0)])

envelope('scenario8a',[102499, 231689],['0.50', '0.73'],[['0', '12919000/23'], ['12919000/23', None]],[(150000, 0)])

envelope('scenario9a',[102410, 134557],['0.50', '0.73'],[['0', '3214700/23'], ['3214700/23', None]],[(150000, 1)])

check('all LY gain',R(11373-8198,10000),R(3175,10000))
check('no BM LY gain',R(11971-8531,10000),R(3440,10000))
check('scenario successes',[i for i,r in enumerate([1561370,1242295,1240130,1138634,1201472,1102381,866663,963626,555060,137308]) if r<150000].count(9),1)
check('scenario count',sum(r<150000 for r in [1561370,1242295,1240130,1138634,1201472,1102381,866663,963626,555060,137308]),1)

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('all',[102433, 395470],['.4957', '.7297'],150000,0,1,'.0001')

robust('noBM',[108453, 418402],['.5146', '.7779'],150000,0,1,'.0001')

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('scenario0a',[90083, 313206],['0.44', '0.58'],150000,0,1,'.01')

robust('scenario1a',[102030, 395933],['0.49', '0.73'],150000,0,1,'.01')

robust('scenario2a',[68482, 252807],['0.37', '0.52'],150000,0,1,'.01')

robust('scenario3a',[93339, 388153],['0.46', '0.72'],150000,0,1,'.01')

robust('scenario4a',[98871, 396396],['0.48', '0.73'],150000,0,1,'.01')

robust('scenario5a',[86466, 343591],['0.50', '0.73'],150000,0,1,'.01')

robust('scenario6a',[62215, 266728],['0.49', '0.73'],150000,0,1,'.01')

robust('scenario7a',[101978, 332035],['0.50', '0.73'],150000,0,1,'.01')

robust('scenario8a',[102499, 231689],['0.50', '0.73'],150000,0,1,'.01')

robust('scenario9a',[102410, 134557],['0.50', '0.73'],150000,1,1,'.01')
a,b=s.symbols('a b',positive=True)
prev=1/(1+a)
now=1/(1+b)
check('Eq1 printed',1-prev/now,(a-b)/(1+a))
check('Eq1 reversed and repaired',1-now/prev,(b-a)/(1+b))
check('Eq1 first interval counterexample',1-R(1,1)/R(1,2),-1)
check('Eq1 repaired first interval',1-R(1,2)/R(1,1),R(1,2))
scale,t0,t1=s.symbols('scale t0 t1',positive=True)
check('Eq2 gamma one rate versus scale at scale 2',((scale*t0-scale*t1)-(t0/scale-t1/scale)).subs({scale:2,t0:0,t1:1}),-R(3,2))
check('Eq2 corrected scale ratio',s.exp(-t1/scale)/s.exp(-t0/scale),s.exp((t0-t1)/scale))

payload = dict(problem_id='cost-effectiveness-sacituzumab-govitec-12913023097286', tool='SymPy', verified=True,
               source_sha256='32d0b5215212453db49aa267d8c22004b64cba9ebae1fd2ab31fed5d823c312e', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
