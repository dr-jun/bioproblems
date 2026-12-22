# PMC13383988 · Dose finding, Statistical Analysis, Fig. 2 and Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13383988/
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
def decode(name,blocks):
    series=[(j,r) for j,row in blocks for r in row]
    for (d,r),(e,_) in zip(series,series[1:]):
        assert e in ((d,d-1) if r=='S' else (d+1,))
    check(name+' successes',sum(r=='S' for j,r in series),45)
    assert series[-1][1]=='S'
    return [(series.count((j,'S')),sum(d==j for d,r in series)) for j in sorted(set(d for d,r in series))]
L=decode('L',[(4,'S'*6),(3,'S'*5),(2,'SSF'),(3,'SSSF'),(4,'S'*9),(3,'SSSF'),(4,'S'*7+'F'),(5,'S'*8),(4,'SS')])
N=decode('N',[(4,'SSSSF'),(5,'S'*6+'F'),(6,'S'*8),(5,'S'*9),(4,'SSS'),(3,'SSF'),(4,'S'*6+'F'),(5,'S'*5),(4,'SF'),(5,'S')])
l=pava('L',20,2,L,[(R(1,10),R(2,3)),(R(3,20),R(11,13)),(R(1,5),R(24,25)),(R(1,4),1)])
n=pava('N',20,3,N,[(R(3,20),R(2,3)),(R(1,5),R(14,17)),(R(1,4),R(21,22)),(R(3,10),1)])
a,b=inverse(l,R(9,10)),inverse(n,R(9,10))
check('L90',a,R(257,1480))
check('N90',b,R(1123,4900))
check('contrast',a-b,-R(20137,362600))
check('relative reduction',1-a/b,R(20137,83102))

payload = dict(problem_id='comparison-ed90-esketamine-suppressing-147dddts609448', tool='SymPy', verified=True,
               source_sha256='04773da70266f51894d1458f55e65a1b89f307e7b16e080ef5de108debc7ae7d', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
