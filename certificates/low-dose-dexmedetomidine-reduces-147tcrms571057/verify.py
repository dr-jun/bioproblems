# PMC12998894 · Statistical Analysis, Fig. 2, Tables 2 and 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12998894/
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

def series(name, start, sequence, step, expected):
    x = start
    pairs, doses = [], []
    for j, event in enumerate(sequence):
        doses.append(x)
        if sequence[j:j+2]=='FS':
            pairs.append(2*x+1)
        x += 1 if event=='F' else -1
    check(name+' pairs',len(pairs),len(expected))
    for j,(a,b) in enumerate(zip(pairs,expected)):
        check(name+' pair '+str(j+1),a,b)
    check(name+' n',len(doses),sequence.count('F')+sequence.count('S'))
    return [(sum(c=='S' for d,c in zip(doses,sequence) if d==j),doses.count(j)) for j in sorted(set(doses))], [R(p,2*step) for p in pairs]

saline, salinePairs = series('saline', 15, 'SFFSFFFSFFSSFSFFFFSSSFSSSFFFFS', 10, [31, 35, 37, 35, 41, 37, 39])
adjunct, adjunctPairs = series('adjunct', 15, 'SSSFFSSFFFFSSFFFSSSFSFSFSFSSFF', 10, [27, 31, 33, 29, 29, 29, 29])
def pava(name,scale,first,counts,expected):
    blocks=[]
    for j,(y,n) in enumerate(counts,first):
        blocks.append((y,n,j*n))
        while len(blocks)>1 and R(*blocks[-2][:2])>R(*blocks[-1][:2]):
            a,b=blocks.pop(),blocks.pop()
            blocks.append(tuple(x+y for x,y in zip(a,b)))
    points=[(R(t,scale*n),R(y,n)) for y,n,t in blocks]
    check(name+' blocks',len(points),len(expected))
    for j,((x,y),(a,b)) in enumerate(zip(points,expected)):
        check(name+' center '+str(j),x,a)
        check(name+' response '+str(j),y,b)
    return points
def inverse(points,p):
    roots=[a+(p-u)*(b-a)/(v-u) for (a,u),(b,v) in zip(points,points[1:]) if u<=p<=v and u<v]
    assert len(set(roots))==1
    return roots[0]
for name,values,mean,sd in [('saline',salinePairs,R(51,28),16),('adjunct',adjunctPairs,R(207,140),10)]:
    check(name+' mean',sum(values)/7,mean)
    var=sum((v-mean)**2 for v in values)/6
    check(name+' sample SD rounding',int(bool((2*sd-1)**2<40000*var) and bool(40000*var<(2*sd+1)**2)),1)
S=pava('saline',10,14,saline,[(R(14,10),0),(R(13,8),R(1,4)),(R(18,10),R(1,2)),(R(19,10),R(3,5)),(2,R(2,3)),(R(21,10),1)])
D=pava('adjunct',10,12,adjunct,[(R(12,10),0),(R(41,30),R(1,3)),(R(61,40),R(3,4)),(R(17,10),1)])
for name,points,start,targets in [('S',S,14,[18,21]),('D',D,12,[14,17])]:
    rates=[0,R(1,4),R(1,4),R(1,4),R(1,2),R(3,5),R(2,3),1] if name=='S' else [0,R(1,3),R(1,3),R(3,4),R(3,4),1]
    for q,t in zip([R(1,2),R(19,20)],targets):
        check(name+' nearest fitted rate '+str(q),min(range(len(rates)),key=lambda j:(abs(rates[j]-q),-j))+start,t)
check('interpolated D50',inverse([(R(14,10),R(1,3)),(R(15,10),R(3,4))],R(1,2)),R(36,25))

payload = dict(problem_id='low-dose-dexmedetomidine-reduces-147tcrms571057', tool='SymPy', verified=True,
               source_sha256='6e33c3cd3a9d96d17d5642f916095b7da6cc0c29a076dae3c9ac250e0578bd51', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
