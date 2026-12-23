# PMC11585044 · Partitioned survival model and ICER calculation, Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11585044/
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

envelope('grade0x',['13154', '21494'],['1.780', '2.019'],[['0', '8340000/239'], ['8340000/239', None]],[(12260, 0), (24520, 0), (36780, 1)])

envelope('grade1x',['15281', '26895'],['2.161', '2.511'],[['0', '232280/7'], ['232280/7', None]],[(12260, 0), (24520, 0), (36780, 1)])

envelope('grade2x',['10291', '24783'],['1.151', '2.204'],[['0', '14492000/1053'], ['14492000/1053', None]],[(12260, 0), (24520, 1), (36780, 1)])

envelope('grade3x',['13154', '21494'],['1.473', '1.595'],[['0', '4170000/61'], ['4170000/61', None]],[(12260, 0), (24520, 0), (36780, 0)])

envelope('grade4x',['15281', '26895'],['1.788', '1.986'],[['0', '5807000/99'], ['5807000/99', None]],[(12260, 0), (24520, 0), (36780, 0)])

envelope('grade5x',['10291', '24783'],['0.951', '1.744'],[['0', '14492000/793'], ['14492000/793', None]],[(12260, 0), (24520, 1), (36780, 1)])


for i,(d,e,f) in enumerate([(8340,239,122),(11614,350,198),(14492,1053,793)]):
    a=36780*R(e,1000)-d
    b=36780*R(f,1000)-d
    check('switch '+str(i),int(bool(a>0 and b<0)),int(i<2))
    check('change in benefit '+str(i),a-b,36780*R(e-f,1000))
    if i<2:check('exact mixture break-even '+str(i),s.expand(a+(b-a)*a/(a-b)))

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('grade0x',['13154', '21494'],['1.780', '2.019'],12260,0,1,'.001')

robust('grade0x',['13154', '21494'],['1.780', '2.019'],24520,0,1,'.001')

robust('grade0x',['13154', '21494'],['1.780', '2.019'],36780,1,1,'.001')

robust('grade1x',['15281', '26895'],['2.161', '2.511'],12260,0,1,'.001')

robust('grade1x',['15281', '26895'],['2.161', '2.511'],24520,0,1,'.001')

robust('grade1x',['15281', '26895'],['2.161', '2.511'],36780,1,1,'.001')

robust('grade2x',['10291', '24783'],['1.151', '2.204'],12260,0,1,'.001')

robust('grade2x',['10291', '24783'],['1.151', '2.204'],24520,1,1,'.001')

robust('grade2x',['10291', '24783'],['1.151', '2.204'],36780,1,1,'.001')

robust('grade3x',['13154', '21494'],['1.473', '1.595'],12260,0,1,'.001')

robust('grade3x',['13154', '21494'],['1.473', '1.595'],24520,0,1,'.001')

robust('grade3x',['13154', '21494'],['1.473', '1.595'],36780,0,1,'.001')

robust('grade4x',['15281', '26895'],['1.788', '1.986'],12260,0,1,'.001')

robust('grade4x',['15281', '26895'],['1.788', '1.986'],24520,0,1,'.001')

robust('grade4x',['15281', '26895'],['1.788', '1.986'],36780,0,1,'.001')

robust('grade5x',['10291', '24783'],['0.951', '1.744'],12260,0,1,'.001')

robust('grade5x',['10291', '24783'],['0.951', '1.744'],24520,1,1,'.001')

robust('grade5x',['10291', '24783'],['0.951', '1.744'],36780,1,1,'.001')

payload = dict(problem_id='first-line-camrelizumab-plus-95549241299393', tool='SymPy', verified=True,
               source_sha256='5b15bbcdca1113b4cf72c113dc9e4d59b3627d31cbfce0733f9d64455249a2b5', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
