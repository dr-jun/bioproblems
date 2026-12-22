# PMC10002929 · §2, §3, Fig. 1, Table 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10002929/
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
levels=[5,4,3,4,3,4,5,6,5,4,3,4,3,2,3,2,3,4,3,4]
good=[int(a>b) for a,b in zip(levels,levels[1:])]+[1]
check('reversals',sum(x<y for x,y in zip(good,good[1:])),6)
check('success',sum(good),11)
data=[(sum(suc for i,suc in zip(levels,good) if i==j),levels.count(j)) for j in range(2,7)]
p=pava('2min',50,2,data,[(R(1,25),0),(R(3,50),R(2,7)),(R(43,500),R(4,5)),(R(3,25),1)])
check('ED50',inverse(p,R(1,2)),R(17,240))
check('ED90',inverse(p,R(9,10)),R(103,1000))

payload = dict(problem_id='adequate-infusion-rate-remimazolam-390jcm12051763', tool='SymPy', verified=True,
               source_sha256='77a7a7f802b5e4c404da9c6334292168f9125ca6c7be0342c30fc8af419ad12a', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
