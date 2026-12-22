# PMC5992775 · Product basis definitions, Eqs. 1–9, asynchronous extension and Eq. 10 · https://pmc.ncbi.nlm.nih.gov/articles/PMC5992775/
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

# Exact product-basis transform. Bit 0=A, 1=B, 2=C.
def pair(n):
    z=s.Matrix(2**n,2**n,lambda i,j:int((int(i)&int(j))==i))
    u=s.Matrix(2**n,2**n,lambda i,j:(-1)**(int(j).bit_count()-int(i).bit_count()) if (int(i)&int(j))==i else 0)
    assert u*z==z*u==s.eye(2**n)
    checks.append(dict(name='two-sided inverse n='+str(n),ok=True,states=2**n))
    return z,u
for n in range(6):
    Z,U=pair(n)
Z,U=pair(3)
def next_state(j):
    a,b,c=[(j>>i)&1 for i in range(3)]
    return (1-b)+2*a*c+4*(a|b)
P=s.zeros(8)
Q=s.zeros(8)
for j in range(8):
    to=next_state(j);P[to,j]=1
    for i in range(3):
        dest=j^((j^to)&(1<<i))
        Q[dest,j]+=1;Q[j,j]-=1
F=Z*P*U
v=s.Matrix(s.symbols('one A B AB C AC BC ABC'))
one,a,b,ab,c,ac,bc,abc=v
for i,w in enumerate([one,one-b,ac,ac-abc,a+b-ab,a-ab,ac,ac-abc]):
    check('Eqs 3-8, row '+str(i),(F*v)[i],w)
idx=[0,1,2,3,5,7]
assert F.extract(idx,[4,6])==s.zeros(6,2)
for n in (0,1,2,9,40):
    check('all initial vectors '+str(n),(F**n*Z-Z*P**n).norm())
    check('closed subsystem '+str(n),(F.extract(idx,idx)**n*Z.extract(idx,range(8))-(Z*P**n).extract(idx,range(8))).norm())
G=Z*Q*U
check('generator intertwines',(G*Z-Z*Q).norm())
check('empty monomial derivative',G.row(0).norm())
for i in range(8):
    for j in range(8):
        bits=[1<<k for k in range(3) if (1<<k)&i]
        assert (Z*Q)[i,j]==sum((Z*Q)[k,j]*Z[i-k,j] for k in bits)
checks.append(dict(name='Eq 10, all single-bit updates',ok=True,entries=64))
eps=R(1,10**24)
w=s.Matrix([1-eps,0,0,0,0,0,0,eps])
check('rare mass recovered exactly',(U*Z*w)[7],eps)
check('zero initial mass', (Z*s.zeros(8,1)).norm())
# Joint transition 00 -> 00 or 11 with equal probability.
check('joint update excess over marginal product',R(1,2)-R(1,2)**2,R(1,4))
check('simultaneous jump missed by Leibniz',1-(0*1+0*1),1)

payload = dict(problem_id='simulating-heterogeneous-populations-boolean-s1291801805919', tool='SymPy', verified=True,
               source_sha256='713ad9a86c45818addabfdab283f81c6df1d541a9211b9716e9bc898356fd1a1', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
