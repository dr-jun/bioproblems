# PMC8458866 · Model structure, Table 2, Supplement eTable 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8458866/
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

envelope('case0x',['239257.68', '432403.81', '306201.03', '562080.09', '270957.76', '484051.49'],['2.13', '2.32', '2.42', '2.61', '2.52', '2.99'],[['0', '3170008/39'], None, None, None, ['3170008/39', '21309373/47'], ['21309373/47', None]],[(100000, 4)])

envelope('case1x',['383934.59', '292035.84', '531232.38', '226457.23', '266916.70', '447383.57'],['1.93', '1.99', '2.22', '1.84', '2.06', '2.25'],[None, None, None, ['0', '4045947/22'], ['4045947/22', '18046687/19'], ['18046687/19', None]],[(100000, 3)])

envelope('case2x',['430319.03', '305880.59', '560916.13', '236457.93', '274316.23', '472416.99'],['2.20', '2.28', '2.54', '2.02', '2.38', '2.72'],[None, None, None, ['0', '1892915/18'], ['1892915/18', '9905038/17'], ['9905038/17', None]],[(100000, 3)])

envelope('case3x',['433510.97', '308711.31', '565971.26', '236575.54', '271005.09', '481316.11'],['2.33', '2.40', '2.62', '2.11', '2.52', '2.95'],[None, None, None, ['0', '3442955/41'], ['3442955/41', '21031102/43'], ['21031102/43', None]],[(100000, 4)])

envelope('case4x',['429619.89', '297001.34', '553849.10', '230135.81', '265428.99', '486760.57'],['2.31', '2.39', '2.60', '2.07', '2.50', '2.76'],[None, None, None, ['0', '3529318/43'], ['3529318/43', '11066579/13'], ['11066579/13', None]],[(100000, 4)])

envelope('case5x',['410713.40', '278153.32', '533362.37', '210638.87', '247524.64', '466098.35'],['2.19', '2.25', '2.44', '1.91', '2.37', '2.53'],[None, None, None, ['0', '3688577/46'], ['3688577/46', '21857371/16'], ['21857371/16', None]],[(100000, 4)])

envelope('case6x',['421502.11', '512913.50', '549596.21', '239124.70', '261303.72', '512913.50'],['2.21', '2.27', '2.50', '1.63', '2.41', '2.62'],[None, None, None, ['0', '1108951/39'], ['1108951/39', '25160978/21'], ['25160978/21', None]],[(100000, 4)])

envelope('case7x',['426299.12', '473138.00', '491614.35', '209482.24', '259626.48', '538847.99'],['2.42', '2.79', '2.90', '2.48', '2.59', '3.11'],[None, None, None, ['0', '5014424/11'], ['5014424/11', '27922151/52'], ['27922151/52', None]],[(100000, 3)])

envelope('case8x',['243437.11', '424916.80'],['2.11', '2.81'],[['0', '2592567/10'], ['2592567/10', None]],[(100000, 0)])

envelope('case9x',['238911.16', '358062.81'],['2.10', '2.79'],[['0', '11915165/69'], ['11915165/69', None]],[(100000, 0)])

envelope('case10x',['235597.22', '296201.96'],['2.09', '2.82'],[['0', '6060474/73'], ['6060474/73', None]],[(100000, 1)])


# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('case0x',['239257.68', '432403.81', '306201.03', '562080.09', '270957.76', '484051.49'],['2.13', '2.32', '2.42', '2.61', '2.52', '2.99'],100000,4,'.01','.01')

robust('case1x',['383934.59', '292035.84', '531232.38', '226457.23', '266916.70', '447383.57'],['1.93', '1.99', '2.22', '1.84', '2.06', '2.25'],100000,3,'.01','.01')

robust('case2x',['430319.03', '305880.59', '560916.13', '236457.93', '274316.23', '472416.99'],['2.20', '2.28', '2.54', '2.02', '2.38', '2.72'],100000,3,'.01','.01')

robust('case3x',['433510.97', '308711.31', '565971.26', '236575.54', '271005.09', '481316.11'],['2.33', '2.40', '2.62', '2.11', '2.52', '2.95'],100000,4,'.01','.01')

robust('case4x',['429619.89', '297001.34', '553849.10', '230135.81', '265428.99', '486760.57'],['2.31', '2.39', '2.60', '2.07', '2.50', '2.76'],100000,4,'.01','.01')

robust('case5x',['410713.40', '278153.32', '533362.37', '210638.87', '247524.64', '466098.35'],['2.19', '2.25', '2.44', '1.91', '2.37', '2.53'],100000,4,'.01','.01')

robust('case6x',['421502.11', '512913.50', '549596.21', '239124.70', '261303.72', '512913.50'],['2.21', '2.27', '2.50', '1.63', '2.41', '2.62'],100000,4,'.01','.01')

robust('case7x',['426299.12', '473138.00', '491614.35', '209482.24', '259626.48', '538847.99'],['2.42', '2.79', '2.90', '2.48', '2.59', '3.11'],100000,3,'.01','.01')

robust('case8x',['243437.11', '424916.80'],['2.11', '2.81'],100000,0,'.01','.01')

robust('case9x',['238911.16', '358062.81'],['2.10', '2.79'],100000,0,'.01','.01')

robust('case10x',['235597.22', '296201.96'],['2.09', '2.82'],100000,1,'.01','.01')

check('reported versus displayed ICER gap 0 4',R('3170008/39')-R('81282'),R('10/39'))

check('reported versus displayed ICER gap 0 5',R('21309373/47')-R('453391'),R('-4/47'))

check('reported versus displayed ICER gap 1 4',R('4045947/22')-R('183906.68'),R('1/550'))

check('reported versus displayed ICER gap 1 5',R('18046687/19')-R('949825.63'),R('3/1900'))

check('reported versus displayed ICER gap 2 4',R('1892915/18')-R('105161.94'),R('1/225'))

check('reported versus displayed ICER gap 2 5',R('9905038/17')-R('582649.29'),R('7/1700'))

check('reported versus displayed ICER gap 3 4',R('3442955/41')-R('83974.51'),R('9/4100'))

check('reported versus displayed ICER gap 3 5',R('21031102/43')-R('489095.40'),R('-1/215'))

check('reported versus displayed ICER gap 4 4',R('3529318/43')-R('82077.16'),R('3/1075'))

check('reported versus displayed ICER gap 4 5',R('11066579/13')-R('851275.31'),R('-3/1300'))

check('reported versus displayed ICER gap 5 4',R('3688577/46')-R('80186.46'),R('-2/575'))

check('reported versus displayed ICER gap 5 5',R('21857371/16')-R('1366085.69'),R('-1/400'))

check('reported versus displayed ICER gap 6 4',R('1108951/39')-R('30382.22'),R('-3797779/1950'))

check('reported versus displayed ICER gap 6 5',R('25160978/21')-R('1198141.81'),R('-1/2100'))

check('reported versus displayed ICER gap 7 4',R('5014424/11')-R('455856.73'),R('-3/1100'))

check('reported versus displayed ICER gap 7 5',R('27922151/52')-R('536964.44'),R('3/1300'))

check('reported versus displayed ICER gap 8 1',R('2592567/10')-R('259256.70'),R('0'))

check('reported versus displayed ICER gap 9 1',R('11915165/69')-R('172683.55'),R('1/1380'))

check('reported versus displayed ICER gap 10 1',R('6060474/73')-R('83020.19'),R('13/7300'))
check('scenario 3 impossible lower product',int(bool(R('30382.215')*R('.77')>R('22179.03'))),1)
check('corrected from printed totals',R('22179.02')/R('.78'),R(1108951,39))

payload = dict(problem_id='cost-effectiveness-frontline-treatment-phar2021718014', tool='SymPy', verified=True,
               source_sha256='7980baaf4f7a48383e81d8a59dce7fdfda97fa3c167389dc81219f2f3cf84243', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
