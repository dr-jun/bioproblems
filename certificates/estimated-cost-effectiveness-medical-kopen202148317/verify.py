# PMC8845022 · Cost-effectiveness analysis, Table 2, Supplement eTables 7–8 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8845022/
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

envelope('cohort0x',[61620, 80254, 82253],['333/100', '91/25', '377/100'],[['0', '515825/11'], None, ['515825/11', None]],[(100000, 2)])

envelope('cohort1x',[58949, 67244, 71059],['17/5', '389/100', '399/100'],[['0', '118500/7'], ['118500/7', '38150'], ['38150', None]],[(100000, 2)])

envelope('cohort2x',[61271, 78550, 79841],['333/100', '92/25', '383/100'],[['0', '37140'], None, ['37140', None]],[(100000, 2)])

envelope('cohort3x',[63848, 90848, 93773],['33/10', '349/100', '18/5'],[['0', '99750'], None, ['99750', None]],[(100000, 2)])

envelope('cohort4x',[104661, 118907, 119018],['59/10', '161/25', '168/25'],[['0', '717850/41'], None, ['717850/41', None]],[(100000, 2)])

envelope('cohort5x',[101862, 100393, 101969],['611/100', '139/20', '36/5'],[None, ['0', '6304'], ['6304', None]],[(100000, 2)])

envelope('cohort6x',[104107, 117023, 115659],['59/10', '131/20', '687/100'],[['0', '1155200/97'], None, ['1155200/97', None]],[(100000, 2)])

envelope('cohort7x',[107348, 135333, 137440],['579/100', '619/100', '643/100'],[['0', '188075/4'], None, ['188075/4', None]],[(100000, 2)])

envelope('cohort8x',[171692, 183045, 181257],['107/10', '1177/100', '312/25'],[['0', '478250/89'], None, ['478250/89', None]],[(100000, 2)])

envelope('cohort9x',[174703, 166797, 163757],['1173/100', '671/50', '1413/100'],[None, None, ['0', None]],[(100000, 2)])

envelope('cohort10x',[170883, 182437, 178152],['1071/100', '301/25', '1279/100'],[['0', '181725/52'], None, ['181725/52', None]],[(100000, 2)])

envelope('cohort11x',[170467, 202053, 204849],['252/25', '276/25', '583/50'],[['0', '1719100/79'], None, ['1719100/79', None]],[(100000, 2)])

# ICERs in the published sequence. The last 30 year mild comparison is strictly dominant.
for h,vec in zip((5,10,30),[(46877,36479,37056,98940),(17497,6346,11966,47389),(5387,None,3498,21798)]):
    check('strict preferred ICER '+str(h),sum(x is None or x<100000 for x in vec),4)
check('5 year severe margin',100000*R('0.30')-29925,75)
check('5 year severe lower limit',100000*R('.29')-29926,-926)
check('5 year severe upper limit',100000*R('.31')-29924,1076)
check('probability mass severe',R('56.8')+3+R('40.2'),100)

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('cohort0x',[61620, 80254, 82253],['333/100', '91/25', '377/100'],100000,2,1,'.01')

robust('cohort1x',[58949, 67244, 71059],['17/5', '389/100', '399/100'],100000,2,1,'.01')

robust('cohort2x',[61271, 78550, 79841],['333/100', '92/25', '383/100'],100000,2,1,'.01')

robust('cohort4x',[104661, 118907, 119018],['59/10', '161/25', '168/25'],100000,2,1,'.01')

robust('cohort5x',[101862, 100393, 101969],['611/100', '139/20', '36/5'],100000,2,1,'.01')

robust('cohort6x',[104107, 117023, 115659],['59/10', '131/20', '687/100'],100000,2,1,'.01')

robust('cohort7x',[107348, 135333, 137440],['579/100', '619/100', '643/100'],100000,2,1,'.01')

robust('cohort8x',[171692, 183045, 181257],['107/10', '1177/100', '312/25'],100000,2,1,'.01')

robust('cohort9x',[174703, 166797, 163757],['1173/100', '671/50', '1413/100'],100000,2,1,'.01')

robust('cohort10x',[170883, 182437, 178152],['1071/100', '301/25', '1279/100'],100000,2,1,'.01')

robust('cohort11x',[170467, 202053, 204849],['252/25', '276/25', '583/50'],100000,2,1,'.01')

payload = dict(problem_id='estimated-cost-effectiveness-medical-kopen202148317', tool='SymPy', verified=True,
               source_sha256='076c8fa3ba13bcb50c7be862f61b40ce0334076c02ec3d7887d5e7c3df59bd56', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
