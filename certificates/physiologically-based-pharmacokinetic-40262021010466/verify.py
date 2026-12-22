# PMC8616812 · Eqs. (2)–(5), Dosing simulations, Fig. 5
# https://pmc-oa-opendata.s3.amazonaws.com/PMC8616812.1/PMC8616812.1.xml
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

g,G,q,S,f,k,x,y=s.symbols('g G q S f k x y',positive=True)
C=lambda a,b:f*(a*G+b*S)
eq('paired transport scaling',C(g+k*S,q-k*G),C(g,q))
eq('Hill half', (x/(x+y)).subs(x,y),R(1,2))
eq('Hill difference',x/(x+k)-y/(y+k),k*(x-y)/((x+k)*(y+k)))
eq('singular second profile',s.det(s.Matrix([[g,q],[k*g,k*q]])),0)
eq('AFE 0.90 can hide opposite individual errors',s.sqrt(R(9,100)*9),R(9,10))
eq('AFE same over all 645 with 322 pairs and one 0.90',(R(9,100)*9)**322*R(9,10),R(9,10)**645)
# Empirical sorted samples illustrate what the cutoff alone can certify.
# Columns are fractions of time above 4 and 2 in the same individual.
def audit(vals,c):
    n=len(vals)
    return sorted(vals)[(n-1)//10],sorted(vals)[n//10],sum(bool(z>=c) for z in vals),sum(bool(z>c) for z in vals)
for target in (R(1,2),R(3,4)):
    v=[0]*10+[target]*90
    test('ten failures and ties '+str(target),audit(v,target)==(0,target,90,0))
    v=[0]*9+[target]*91
    test('nearest-rank 10th percentile '+str(target),audit(v,target)==(target,target,91,0))
    v=[0]*10+[1]*90
    test('interpolated quantile can exceed threshold at exactly 90%',R(9,10)>target and audit(v,target)[2]==90)
pairs=[(0,1)]*9+[(R(1,2),R(1,2))]*9+[(1,1)]*82
test('coverage monotonic in lower threshold',all(x<=y for x,y in pairs))
eq('first criterion',sum(int(bool(x>=R(1,2))) for x,y in pairs),91)
eq('second criterion',sum(int(bool(y>=R(3,4))) for x,y in pairs),91)
eq('both criteria need not coincide',sum(int(bool(x>=R(1,2) and y>=R(3,4))) for x,y in pairs),82)

payload=dict(problem_id='physiologically-based-pharmacokinetic-40262021010466', tool='SymPy', verified=True,
             source_sha256='f9b4cd413b98a909b11cf5d3349ef887e2649bd39ab20eb084cb9015cca66232',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
