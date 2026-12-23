# PMC10409993 · Markov model, Weibull parameters, Tables 1, 3 and 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10409993/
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

envelope('overall',[10891, 90558],['.83', '1.14'],[['0', '7966700/31'], ['7966700/31', None]],[(38201, 0)])


check('overall rounding',int(bool(R('.305')<R(79667,253148)<R('.315'))),1)
check('price margin',79667-38201*R('.31'),R('67824.69'))
check('female subgroup text exception',int(-376641<38201),1)

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('overall',[10891, 90558],['.83', '1.14'],38201,0,1,'.01')

ratios=[199885, 322140, 186283, -376641, 233047, 293647, 201825, 270335, 766758, 177590, 199170, 128741, 258399, 235853, 243136, 159009, 236383, 160358, 255203, 211747, 899626]
check('strictly above threshold',sum(x>38201 for x in ratios),20)
check('lowest positive ratio',min(x for x in ratios if x>0),128741)

payload = dict(problem_id='cost-effectiveness-cemiplimab-plus-har20231171302', tool='SymPy', verified=True,
               source_sha256='061e9454ec6b685c5beb5ac0b7740db2989b5667cfb3f1741c4c4ac6ff22fb5d', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
