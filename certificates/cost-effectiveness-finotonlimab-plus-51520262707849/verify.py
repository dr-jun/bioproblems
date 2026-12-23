# PMC13418480 · INHB and INMB equations, survival transformations, Tables 2–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13418480/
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

envelope('model0x',['10303.10', '58595.49'],['1.25', '2.18'],[['0', '4829239/93'], ['4829239/93', None]],[(27906, 0)])

envelope('model1x',['10079.10', '54151.96'],['1.22', '2.05'],[['0', '4407286/83'], ['4407286/83', None]],[(27906, 0)])

envelope('model2x',['9931.59', '51257.73'],['1.20', '1.95'],[['0', '1377538/25'], ['1377538/25', None]],[(27906, 0)])

envelope('model3x',['10303.10', '42437.90'],['1.25', '2.18'],[['0', '1071160/31'], ['1071160/31', None]],[(27906, 0)])

envelope('model4x',['11042.39', '67195.72'],['1.34', '2.49'],[['0', '5615333/115'], ['5615333/115', None]],[(27906, 0)])

envelope('model5x',['9028.05', '44560.59'],['1.10', '2.01'],[['0', '3553254/91'], ['3553254/91', None]],[(27906, 0)])


d,c,w=s.symbols('d c w',positive=True)
check('benefit conversion',w*(d-c/w),d*w-c)
check('ratio relation',w*d-c,d*(w-c/d))

# Closed rounding limits on differences of the printed arm totals.
def robust(label,c,y,w,i,ec,eq):
    c,y,w,ec,eq=list(map(R,c)),list(map(R,y)),R(w),R(ec),R(eq)
    margin=min(w*(y[i]-e)-c[i]+d for j,(d,e) in enumerate(zip(c,y)) if j!=i)
    check(label+' worst rounding corner '+str(w),int(bool(margin>ec+w*eq)),1)


robust('model0x',['10303.10', '58595.49'],['1.25', '2.18'],27906,0,'.01','.01')

robust('model1x',['10079.10', '54151.96'],['1.22', '2.05'],27906,0,'.01','.01')

robust('model2x',['9931.59', '51257.73'],['1.20', '1.95'],27906,0,'.01','.01')

robust('model3x',['10303.10', '42437.90'],['1.25', '2.18'],27906,0,'.01','.01')

robust('model4x',['11042.39', '67195.72'],['1.34', '2.49'],27906,0,'.01','.01')

robust('model5x',['9028.05', '44560.59'],['1.10', '2.01'],27906,0,'.01','.01')

prices=[['8930.28', '9797.63', '10664.98', '11532.33', '12399.68', '13267.03', '14134.37', '15001.72', '15869.07', '16736.42'], ['12837.27', '13704.62', '14571.97', '15439.32', '16306.67', '17174.01', '18041.36', '18908.71', '19776.06', '20643.41'], ['16744.26', '17611.61', '18478.96', '19346.31', '20213.65', '21081.00', '21948.35', '22815.70', '23683.05', '24550.40'], ['20651.25', '21518.60', '22385.94', '23253.29', '24120.64', '24987.99', '25855.34', '26722.69', '27590.04', '28457.39'], ['24558.24', '25425.58', '26292.93', '27160.28', '28027.63', '28894.98', '29762.33', '30629.68', '31497.03', '32364.37'], ['28465.22', '29332.57', '30199.92', '31067.27', '31934.62', '32801.97', '33669.32', '34536.66', '35404.01', '36271.36'], ['32372.21', '33239.56', '34106.91', '34974.26', '35841.61', '36708.96', '37576.30', '38443.65', '39311.00', '40178.35'], ['36279.20', '37146.55', '38013.90', '38881.25', '39748.59', '40615.94', '41483.29', '42350.64', '43217.99', '44085.34'], ['40186.19', '41053.54', '41920.89', '42788.23', '43655.58', '44522.93', '45390.28', '46257.63', '47124.98', '47992.33'], ['44093.18', '44960.52', '45827.87', '46695.22', '47562.57', '48429.92', '49297.27', '50164.62', '51031.97', '51899.31']]
pairs=[('53063.00', '-19985.92'), ('60787.38', '-26122.54'), ('74602.83', '-37098.19'), ('45304.36', '-16189.20'), ('51899.31', '-22325.82'), ('63694.74', '-33301.47'), ('39525.17', '-12392.48'), ('45278.84', '-18529.10'), ('55569.59', '-29504.75')]
sub=[('51920.90', '-33787.29', '-1.21'), ('56135.86', '-39702.94', '-1.42'), ('48466.63', '-30492.50', '-1.09'), ('96776.30', '-40322.48', '-1.44'), ('53588.40', '-38230.08', '-1.37'), ('51576.81', '-30614.86', '-1.10'), ('62726.03', '-40207.84', '-1.44'), ('26781.61', '3161.91', '0.11'), ('71163.12', '-60603.00', '-2.17'), ('27824.25', '184.94', '0.01'), ('59637.90', '-57107.75', '-2.05'), ('53386.79', '-25740.03', '-0.92'), ('28201.27', '-735.86', '-0.03'), ('61239.06', '-39603.20', '-1.42'), ('47464.65', '-36184.24', '-1.30'), ('73888.12', '-20188.16', '-0.72'), ('49956.59', '-67875.61', '-2.43'), ('38467.72', '-18461.87', '-0.66'), ('61788.97', '-48059.67', '-1.72'), ('46757.81', '-32174.70', '-1.15'), ('70974.40', '-71811.15', '-2.57'), ('46878.72', '-167728.11', '-6.01'), ('34554.91', '-16972.51', '-0.61'), ('68505.65', '-38562.69', '-1.38')]

assert len(prices)==10 and len(sub)==24 and len(pairs)==9
for i,row in enumerate(prices):
    assert len(row)==10
    for j,z in enumerate(row):
        expected=i<3 or (i==3 and j<9) or (i==4 and j<4)
        check('joint price '+str((i+1,j+1)),int(bool(R(z)<27906)),int(expected))
        if i:assert R(z)>R(prices[i-1][j])
        if j:assert R(z)>R(row[j-1])
for i,(r,m) in enumerate(pairs):
    check('utility-price '+str(i),int(bool(R(r)>27906 and R(m)<0)),1)
for i,(r,m,h) in enumerate(sub):
    check('subgroup signs '+str(i),int(bool((R(r)<27906)==(R(m)>0)==(R(h)>0))),1)
    check('subgroup units '+str(i),int(bool(abs(R(m)/27906-R(h))<=R('.0051'))),1)
check('positive subgroup count',sum(int(bool(R(x[1])>0)) for x in sub),2)

payload = dict(problem_id='cost-effectiveness-finotonlimab-plus-51520262707849', tool='SymPy', verified=True,
               source_sha256='5957f9c5859ef719472c4ebe4d11a88eff8e694a433621e5341a1de35e4b1c89', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
