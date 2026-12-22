# PMC10204055 · Model structure and survival extrapolation, Tables 1 and 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10204055/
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

envelope('low0x',[0, 149222],['0', '47/100'],[['0', '14922200/47'], ['14922200/47', None]],[(150000, 0), (300000, 0), (600000, 1)])

envelope('low1x',[0, 120327],['0', '17/50'],[['0', '6016350/17'], ['6016350/17', None]],[(150000, 0)])

envelope('low2x',[0, 194869],['0', '3/4'],[['0', '779476/3'], ['779476/3', None]],[(150000, 0)])

envelope('low3x',[0, 149222],['0', '53/100'],[['0', '14922200/53'], ['14922200/53', None]],[(150000, 0)])

envelope('low4x',[0, 149222],['0', '63/100'],[['0', '14922200/63'], ['14922200/63', None]],[(150000, 0)])

envelope('low5x',[0, 149222],['0', '17/25'],[['0', '3730550/17'], ['3730550/17', None]],[(150000, 0)])

envelope('low6x',[0, 92695],['0', '47/100'],[['0', '9269500/47'], ['9269500/47', None]],[(150000, 0)])

envelope('low7x',[0, 70698],['0', '47/100'],[['0', '7069800/47'], ['7069800/47', None]],[(150000, 0)])

envelope('low8x',[0, 36169],['0', '47/100'],[['0', '3616900/47'], ['3616900/47', None]],[(150000, 1)])

l,H0,H1=s.symbols('lambda H0 H1',positive=True)
check('Weibull conditional survival',s.exp(-H1)/s.exp(-H0),s.exp(H0-H1))
check('Weibull t=1 sign reversal',(1-s.exp(l))+s.exp(l)*(1-s.exp(-l)))
for l in map(R,['.033803','.098228','.03146','.087882','.079640','.19410']):
    check('Table 1 first-cycle negative '+str(l),int(bool(1-s.exp(l)<0)),1)
for i,(w,c,e,b,h) in enumerate([(150000,149222,47,-78722,-52),(300000,149222,47,-8222,-3),(600000,149222,47,132778,22),(150000,120327,34,-69327,-46),(150000,194869,75,-82369,-55),(150000,149222,53,-69722,-46),(150000,149222,63,-54722,-36),(150000,149222,68,-47222,-31),(150000,92695,47,-22195,-15),(150000,70698,47,-198,0),(150000,36169,47,34331,23)]):
    check('INMB '+str(i),w*R(e,100)-c,b)
    check('INHB printed precision '+str(i),int(abs(100*b-h*w)*2<=w),1)

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('low0x',[0, 149222],['0', '47/100'],150000,0,'.5','.005')

robust('low0x',[0, 149222],['0', '47/100'],300000,0,'.5','.005')

robust('low0x',[0, 149222],['0', '47/100'],600000,1,'.5','.005')

robust('low1x',[0, 120327],['0', '17/50'],150000,0,'.5','.005')

robust('low2x',[0, 194869],['0', '3/4'],150000,0,'.5','.005')

robust('low3x',[0, 149222],['0', '53/100'],150000,0,'.5','.005')

robust('low4x',[0, 149222],['0', '63/100'],150000,0,'.5','.005')

robust('low5x',[0, 149222],['0', '17/25'],150000,0,'.5','.005')

robust('low6x',[0, 92695],['0', '47/100'],150000,0,'.5','.005')

robust('low8x',[0, 36169],['0', '47/100'],150000,1,'.5','.005')

payload = dict(problem_id='cost-effectiveness-trastuzumab-deruxte-88359231169983', tool='SymPy', verified=True,
               source_sha256='b2b35df482b10d0d9039df65d7adc5bf6084a6d17cb9564e0f7620a110be9b56', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
