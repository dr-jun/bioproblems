# PMC10570871 · Economic analysis, Tables 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10570871/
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

envelope('ten',[48239, 55160, 139809, 98137, 157847],['769/100', '777/100', '157/20', '31/4', '389/50'],[['0', '173025/2'], ['173025/2', '2116225/2'], ['2116225/2', None], None, None],[(100000, 1), (150000, 1)])

envelope('long',[142953, 152115, 289577],['833/50', '1697/100', '867/50'],[['0', '916200/31'], ['916200/31', '13746200/37'], ['13746200/37', None]],[(100000, 1), (150000, 1)])

envelope('real',[48261, 55163, 139810],['763/100', '387/50', '196/25'],[['0', '690200/11'], ['690200/11', '846470'], ['846470', None]],[(100000, 1), (150000, 1)])

envelope('retain',[48239, 52974, 135764],['769/100', '779/100', '159/20'],[['0', '47350'], ['47350', '1034875/2'], ['1034875/2', None]],[(100000, 1), (150000, 1)])

envelope('surgery',[48239, 55160, 139809, 77394, 87956, 98137, 157847],['769/100', '777/100', '157/20', '391/50', '781/100', '31/4', '389/50'],[['0', '173025/2'], ['173025/2', '444680'], ['2080500', None], ['444680', '2080500'], None, None, None],[(100000, 1), (150000, 1)])

envelope('metformin',[48239, 55160, 139809, 52254],['769/100', '777/100', '157/20', '194/25'],[['0', '401500/7'], ['290600', '2116225/2'], ['2116225/2', None], ['401500/7', '290600']],[(100000, 3), (150000, 3)])

for i,(a,b) in enumerate([(93618,1079476),(30097,370928),(59893,852608),(52325,503043),(93618,469056),(64090,257747)]):
    check('reported bracket '+str(i),int(a<100000<150000<b),1)
check('metformin extra rounding margin',2904-150000*R(15,1000),654)

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('ten',[48239, 55160, 139809, 98137, 157847],['769/100', '777/100', '157/20', '31/4', '389/50'],100000,1,1,'.01')

robust('ten',[48239, 55160, 139809, 98137, 157847],['769/100', '777/100', '157/20', '31/4', '389/50'],150000,1,1,'.01')

robust('long',[142953, 152115, 289577],['833/50', '1697/100', '867/50'],100000,1,1,'.01')

robust('long',[142953, 152115, 289577],['833/50', '1697/100', '867/50'],150000,1,1,'.01')

robust('real',[48261, 55163, 139810],['763/100', '387/50', '196/25'],100000,1,1,'.01')

robust('real',[48261, 55163, 139810],['763/100', '387/50', '196/25'],150000,1,1,'.01')

robust('retain',[48239, 52974, 135764],['769/100', '779/100', '159/20'],100000,1,1,'.01')

robust('retain',[48239, 52974, 135764],['769/100', '779/100', '159/20'],150000,1,1,'.01')

robust('surgery',[48239, 55160, 139809, 77394, 87956, 98137, 157847],['769/100', '777/100', '157/20', '391/50', '781/100', '31/4', '389/50'],100000,1,1,'.01')

robust('surgery',[48239, 55160, 139809, 77394, 87956, 98137, 157847],['769/100', '777/100', '157/20', '391/50', '781/100', '31/4', '389/50'],150000,1,1,'.01')

robust('metformin',[48239, 55160, 139809, 52254],['769/100', '777/100', '157/20', '194/25'],100000,3,1,'.01')

payload = dict(problem_id='cost-effectiveness-antiobesity-drugs-kopen202336400', tool='SymPy', verified=True,
               source_sha256='b59d6e9e55bd5bbd6aec15df60ae5ef8e8fa6b0603b586d8c0d15b85d24183b0', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
