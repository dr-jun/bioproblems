# 2610.40447 · Lineage inpainting, randomized-order metric propositions, binary energy expansion and feature-table bias–variance; synthetic fork and PEtracer
# https://arxiv.org/src/2610.40447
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

from itertools import product,combinations
N=3
xs=list(product([-1,1],repeat=N))
def parity(x,A):return s.prod(x[j] for j in A)
A=list(range(3))
P={x:R(1,8) for x in xs}
Q={x:R(int(parity(x,A)==1),4) for x in xs}
def mom(P,S):return sum(P[x]*parity(x,S) for x in xs)
eq('uniform law',sum(P.values()),1)
eq('parity law',sum(Q.values()),1)
for r in range(3):
    for S in combinations(A,r):eq('same lower-order moment '+str(S),mom(P,S),mom(Q,S))
eq('third moment separates',mom(Q,A)-mom(P,A),1)
for v in [-1,1]:
    for w in [-1,1]:
        eq('parent conditional '+str((v,w)),sum(x*Q[x,v,w] for x in [-1,1]),R(v*w,4))
def dist(x,y):return s.sqrt(sum((v-w)**2 for v,w in zip(x,y)))
ed=-sum((P[x]-Q[x])*(P[y]-Q[y])*dist(x,y) for x in xs for y in xs)
eq('whole-fork energy',ed,(3-3*s.sqrt(2)+s.sqrt(3))/4)
test('positive separation',ed>0,ed)
def coeff(n,r):
    return -R(2,2**n)*sum((-1)**i*s.binomial(r,i)*s.binomial(n-r,j)*s.sqrt(i+j)
          for i in range(r+1) for j in range(n-r+1))
eq('Walsh weight',coeff(3,3),ed)
eq('one state',coeff(1,1),1)
test('strict weight on the path triple',coeff(3,2)>0,coeff(3,2))
z,w,n=s.symbols('z w n',positive=True)
eq('plug-in mean square bias',(z-w)**2+(1-z**2+1-w**2)/n,
       2/n+(1-1/n)*(z**2+w**2)-2*z*w)
eq('uniform parent Brier risk',sum(P[x]*x[0]**2 for x in xs),1)
eq('parity Brier risk',sum(Q[x]*(x[0]-x[1]*x[2])**2 for x in xs))

payload=dict(problem_id='learning-developmental-dynamics-lineag-261040447', tool='SymPy', verified=True,
             source_sha256='e48702fb9b3e70e2849f1b301a1bc91d7b18ace9a282582fc575b1b9e72ea3fd',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
