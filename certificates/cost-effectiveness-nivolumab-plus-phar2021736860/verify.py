# PMC8711761 · Methods, Table 2, Supplement eTable 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8711761/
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

envelope('case0x',['483352.7', '198320.1'],['2.97', '2.41'],[['7125815/14', None], ['0', '7125815/14']],[(150000, 1)])

envelope('case1x',['419436', '199450'],['2.94', '2.40'],[['10999300/27', None], ['0', '10999300/27']],[(150000, 1)])

envelope('case2x',['361998', '200080'],['2.97', '2.43'],[['8095900/27', None], ['0', '8095900/27']],[(150000, 1)])

envelope('case3x',['297240', '199465'],['2.96', '2.41'],[['1955500/11', None], ['0', '1955500/11']],[(150000, 1)])

envelope('case4x',['447326', '186327'],['2.24', '1.96'],[['6524975/7', None], ['0', '6524975/7']],[(150000, 1)])

envelope('case5x',['477585', '196161'],['2.74', '2.27'],[['28142400/47', None], ['0', '28142400/47']],[(150000, 1)])

envelope('case6x',['485649', '198710'],['2.89', '2.37'],[['7173475/13', None], ['0', '7173475/13']],[(150000, 1)])

envelope('case7x',['477440', '169017'],['2.81', '1.88'],[['30842300/93', None], ['0', '30842300/93']],[(150000, 1)])

envelope('case8x',['374961', '170663'],['2.83', '1.90'],[['20429800/93', None], ['0', '20429800/93']],[(150000, 1)])

envelope('case9x',['268152', '169935'],['2.82', '1.90'],[['2455425/23', None], ['0', '2455425/23']],[(150000, 0)])

envelope('case10x',['163308', '170258'],['2.82', '1.91'],[['0', None], None],[(150000, 0)])


# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('case0x',['483352.7', '198320.1'],['2.97', '2.41'],150000,1,1,'.01')

robust('case1x',['419436', '199450'],['2.94', '2.40'],150000,1,1,'.01')

robust('case2x',['361998', '200080'],['2.97', '2.43'],150000,1,1,'.01')

robust('case3x',['297240', '199465'],['2.96', '2.41'],150000,1,1,'.01')

robust('case4x',['447326', '186327'],['2.24', '1.96'],150000,1,1,'.01')

robust('case5x',['477585', '196161'],['2.74', '2.27'],150000,1,1,'.01')

robust('case6x',['485649', '198710'],['2.89', '2.37'],150000,1,1,'.01')

robust('case7x',['477440', '169017'],['2.81', '1.88'],150000,1,1,'.01')

robust('case8x',['374961', '170663'],['2.83', '1.90'],150000,1,1,'.01')

robust('case9x',['268152', '169935'],['2.82', '1.90'],150000,0,1,'.01')

robust('case10x',['163308', '170258'],['2.82', '1.91'],150000,0,1,'.01')

check('reported versus displayed ICER gap 0 0',R('7125815/14')-R('508987'),R('-3/14'))

check('reported versus displayed ICER gap 1 0',R('10999300/27')-R('410584'),R('-86468/27'))

check('reported versus displayed ICER gap 2 0',R('8095900/27')-R('295405'),R('119965/27'))

check('reported versus displayed ICER gap 3 0',R('1955500/11')-R('177747'),R('283/11'))

check('reported versus displayed ICER gap 4 0',R('6524975/7')-R('929570'),R('17985/7'))

check('reported versus displayed ICER gap 5 0',R('28142400/47')-R('603897'),R('-240759/47'))

check('reported versus displayed ICER gap 6 0',R('7173475/13')-R('547448'),R('56651/13'))

check('reported versus displayed ICER gap 7 0',R('30842300/93')-R('332839'),R('-111727/93'))

check('reported versus displayed ICER gap 8 0',R('20429800/93')-R('220266'),R('-54938/93'))

check('reported versus displayed ICER gap 9 0',R('2455425/23')-R('107004'),R('-5667/23'))
for n,c,q,i in [(1,219986,54,410584),(2,161918,54,295405),(3,97775,55,177747),(4,260999,28,929570),(5,281424,47,603897),(6,286939,52,547448),(7,308423,93,332839),(8,204298,93,220266),(9,98217,92,107004),(10,-6950,91,-7584)]:
    check('scenario rounding '+str(n),int(bool(abs(R(c,i)-R(q,100))<R(1,100))),1)
check('printed LY ICER rounding',int(bool(abs(R('285032.6')-483106*R('.59'))<R('.295'))),1)

payload = dict(problem_id='cost-effectiveness-nivolumab-plus-phar2021736860', tool='SymPy', verified=True,
               source_sha256='264335fdc05b07c264c71f26b01c74d1996310a4e5bf579cc276a5cc72d58242', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
