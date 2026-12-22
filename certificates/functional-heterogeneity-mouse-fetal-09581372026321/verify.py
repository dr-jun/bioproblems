# PMC13720434 · Output activity and Lineage bias, Eqs. (1)–(3), Supplementary Table S2
# https://pmc-oa-opendata.s3.amazonaws.com/PMC13720434.1/PMC13720434.1.xml
import hashlib, json
from pathlib import Path
import sympy as s
R=s.Rational
checks=[]
def eq(label,lhs,rhs=0):
    if s.simplify(lhs-rhs) != 0:
        raise AssertionError((label,lhs,rhs))
    checks.append(dict(name=label,ok=True,value=str(lhs)))
def test(label,prop,value=True):
    if not prop:
        raise AssertionError(label)
    checks.append(dict(name=label,ok=True,value=str(value)))

# S2: recipient, H, K, Mk, Ery, GM, Ly in original row order.
counts = [
    (1, 5, 17, 12, 0, 4, 1),
    (1, 19, 78, 59, 1, 12, 0),
    (1, 1, 78, 5, 0, 58, 8),
    (1, 1, 100, 8, 8, 67, 4),
    (1, 1, 61, 6, 3, 26, 22),
    (1, 3, 57, 15, 3, 32, 1),
    (1, 1, 48, 5, 5, 33, 2),
    (1, 1, 38, 6, 0, 29, 1),
    (1, 3, 396, 48, 19, 265, 22),
    (1, 1, 34, 3, 3, 17, 4),
    (1, 1, 35, 14, 1, 17, 1),
    (1, 2, 35, 22, 0, 10, 0),
    (1, 21, 430, 69, 36, 227, 27),
    (1, 20, 350, 53, 22, 243, 4),
    (1, 1, 7, 1, 0, 5, 0),
    (1, 1, 4, 1, 0, 1, 0),
    (1, 13, 348, 47, 21, 192, 27),
    (1, 1, 4, 1, 2, 1, 0),
    (1, 1, 2, 0, 0, 0, 2),
    (1, 1, 4, 3, 0, 1, 0),
    (1, 4, 197, 16, 15, 123, 12),
    (1, 11, 164, 43, 13, 89, 3),
    (1, 2, 126, 15, 2, 103, 1),
    (10, 2, 50, 5, 10, 26, 9),
    (2, 851, 4121, 1465, 424, 857, 59),
    (2, 1, 3, 3, 0, 0, 0),
    (2, 7, 26, 17, 1, 3, 0),
    (2, 6, 19, 8, 0, 4, 0),
    (2, 2, 30, 11, 6, 3, 0),
    (2, 2, 5, 2, 0, 0, 0),
    (2, 1, 8, 1, 1, 2, 0),
    (2, 145, 1248, 417, 123, 448, 10),
    (2, 77, 313, 131, 16, 38, 0),
    (2, 199, 475, 273, 40, 83, 2),
    (2, 19, 42, 30, 3, 2, 1),
    (2, 17, 629, 199, 93, 125, 7),
    (2, 2, 7, 3, 0, 4, 0),
    (2, 4, 162, 44, 22, 47, 4),
    (2, 8, 78, 39, 6, 21, 0),
    (3, 11, 1200, 178, 116, 571, 69),
    (3, 68, 673, 214, 112, 228, 15),
    (3, 2, 42, 2, 0, 0, 28),
    (3, 1, 19, 2, 1, 2, 9),
    (4, 2, 220, 49, 14, 76, 62),
    (4, 1, 3, 2, 0, 0, 0),
    (4, 19, 214, 119, 18, 39, 2),
    (4, 7, 191, 37, 14, 87, 18),
    (4, 2, 27, 17, 1, 1, 4),
    (5, 93, 2181, 219, 97, 1594, 54),
    (5, 9, 1987, 187, 86, 1453, 45),
    (5, 16, 1811, 103, 66, 1442, 59),
    (5, 3, 122, 9, 3, 85, 11),
    (6, 673, 3461, 994, 348, 787, 179),
    (6, 1, 32, 5, 6, 13, 0),
    (7, 901, 4401, 1578, 607, 1205, 33),
    (7, 1, 24, 6, 4, 10, 0),
    (7, 4, 278, 22, 24, 176, 3),
    (8, 49, 508, 174, 40, 188, 25),
    (8, 77, 1306, 599, 137, 401, 25),
    (8, 131, 1975, 733, 69, 811, 161),
    (8, 6, 1636, 369, 229, 910, 61),
    (8, 7, 1234, 262, 63, 702, 165),
    (8, 4, 8, 4, 0, 3, 0),
    (9, 611, 2068, 1207, 258, 347, 33),
    (9, 5, 529, 110, 75, 205, 43),
    (9, 2, 24, 7, 7, 7, 0),
]
observed_digest='86eafd6a3da108e6fa943abe34a89bc7099f2b9d1ffa55e8028c225eef199ab9'
observed_activity=[0.12586197018231,0.152235901328128,2.86025667799214,3.66699574101556,2.23686740201949,0.702234737039801,1.76015795568747,1.39345838158591,4.87868343627652,1.24677855194529,1.28344850935545,0.645519929726515,0.759365971589179,0.648974633401514,0.256689701871089,0.146679829640622,0.992399480964431,0.146679829640622,0.0733399148203112,0.146679829640622,1.82206610108858,0.552623807349066,2.32387174701545,0.0444400004444,0.898660287755964,0.490976641386597,0.676433459670691,0.574901809607183,2.60914019491373,0.434856699152289,1.30927104369759,1.59601161506883,0.753162775892534,0.442729948099223,0.407410462261175,6.81365711376385,0.608799378813204,7.27319050961833,1.77981975066818,4.37746869882999,0.397385392205153,0.839847516465547,0.75677194313194,4.69616921358102,0.12787943581793,0.481518532638686,1.16618305489342,0.57634803984858,0.446182734757908,4.19535205135845,2.1521210824289,0.770702894248322,0.992830996724507,5.78781236769758,0.939326017826283,4.23193919631882,13.0701525272379,0.38272654383227,0.626270091703573,0.556760877265802,10.0257534271037,6.48610864810931,0.0733717630885217,0.797362090539135,24.6229948955576,2.74255212744347]
# Effective totals recovered by inverting the normalized ratios.
totals=[(119,3207,518,197,1905,209),(1341,7225,2666,744,1648,85),
        (82,2042,402,236,805,206),(31,725,236,51,212,125),
        (121,6359,531,262,4761,203),(675,3496,1000,354,800,179),
        (907,4716,1606,635,1400,40),(274,7418,2156,550,3335,839),
        (618,2623,1324,340,559,78),(2,1125,38,41,496,526)]
eps=R(1,10000)
def score(a,b,S,U):
    return R(a,S)/(R(b,U)+eps)
pred=[];mismatch=0
for i,(m,h,k,*out) in enumerate(counts):
    H,K,*T=totals[m-1]
    activity=score(k,h,K,H)
    assert abs(activity-R(str(observed_activity[i])))<R(1,10**10)
    pred.append(activity)
    for x,t in zip(out,T):
        v=score(x,k-x,t,K-t)
        pred.append(v)
        mismatch+=int(bool(abs(v-x/(k-x+eps))>R(1,10**8)))
test('S2 rounded integer vector at scale 10^8, 66 times 5',len(pred)==330 and
     hashlib.sha256(str([int(round(q*10**8)) for q in pred]).encode()).hexdigest()==observed_digest,
     observed_digest)
test('published count ratio misses',mismatch>0,mismatch)
eq('m1 first row printed',12/(5+eps),R(120000,50001))
eq('m1 first row normalized',pred[1],R(12,518)/(R(5,2689)+eps))
for m,(H,K,*T) in enumerate(totals,1):
    subset=[row for row in counts if row[0]==m]
    test('denominators include listed counts '+str(m),sum(r[1] for r in subset)<=H and
         sum(r[2] for r in subset)<=K and all(sum(r[3+j] for r in subset)<=T[j] for j in range(4)),(H,K,T))
    if m==10: continue
    pts=[(r[1],r[2]/pred[5*i]) for i,r in enumerate(counts) if r[0]==m and r[2]]
    x,y=min(pts);z,v=max(pts)
    slope=(v-y)/(z-x)
    eq('output total '+str(m),(y-slope*x)/eps,K)
    eq('HSC total '+str(m),K/slope,H)
a,b,S,U=s.symbols('a b S U',positive=True)
eq('reciprocal identity',a/(a/S/(b/U+eps)),S/U*b+eps*S)
eq('m10 displayed activity',score(50,2,1125,2),R(4000,90009))
test('equal abundance under exact relative fractions',score(3,2,30,20)<1,score(3,2,30,20))

payload=dict(problem_id='functional-heterogeneity-mouse-fetal-09581372026321', tool='SymPy', verified=True,
             source_sha256='f83329366995a0f03a9921b1a99e08eb4b1c030c6d372cc4c0856b09e546c84e',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
