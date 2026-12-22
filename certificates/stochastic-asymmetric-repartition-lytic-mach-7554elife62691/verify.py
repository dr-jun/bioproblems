# PMC7867409 · Fig. 6E, binomial model and Formula A · https://pmc.ncbi.nlm.nih.gov/articles/PMC7867409/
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

from math import comb
from collections import defaultdict
r = s.symbols('r')
P = s.Matrix([[1+r,1-r],[1-r,1+r]])/2
check("one-step centered eigenvector", (P*s.Matrix([-1,1]))[1],r)
check("lag two correlation", (P**2)[0,0]*2-1,r**2)
check("all-pairs claim gap at r=1/2", (r-r**2).subs(r,R(1,2)),R(1,4))
def compositions(k,m):
    return int(k==0) if m==0 else (comb(k-1,m-1) if k>=m else 0)
def count(n,k,h):
    a,b=(h+1)//2,(h+2)//2
    return compositions(k,a)*compositions(n-k,b)+compositions(k,b)*compositions(n-k,a)
def tail(n,k):
    return 5*k<2*n or 5*k>3*n
n=90
weights=[sum(count(n,k,h) for k in range(n+1) if tail(n,k)) for h in range(n)]
check("independence all classes",sum(abs(sum(count(n,k,h) for h in range(n))-comb(n,k)) for k in range(n+1)))
check("strict boundaries at counts 36,54",sum(weights),2*sum(comb(n,k) for k in range(36)))
errors=0
seq=[]
for j in range(51):
    stay,flip=50+j,50-j
    a,b=[1,0],[0,1]
    for i in range(1,n):
        a,b=[stay*x+flip*y for x,y in zip(a,b)]+[0],[0]+[flip*x+stay*y for x,y in zip(a,b)]
    denom=2*100**(n-1)
    num=sum(w*stay**(n-1-h)*flip**h for h,w in enumerate(weights))
    errors+=abs(sum(a+b)-denom)+abs(num-sum(x+y for k,(x,y) in enumerate(zip(a,b)) if tail(n,k)))
    seq.append(R(num,denom))
check("run formula vs two-state recursion, every published grid point",errors)
check("full persistence",seq[-1],1)
check("independent end",seq[0],R(sum(weights),2**90))
check("grid strict increases",sum(int(x<y) if isinstance(x<y,bool) else (1 if x<y else 0) for x,y in zip(seq,seq[1:])),50)
check("mid-grid complement",seq[25]+sum(R(count(90,k,h)*3**(89-h),2*4**89) for k in range(36,55) for h in range(90)),1)
# The 37-particle inverse probability in Fig. 6F
W=[sum(count(37,k,h) for k in range(38) if tail(37,k)) for h in range(37)]
def p37(q):
    return sum(w*(1+q)**(36-h)*(1-q)**h for h,w in enumerate(W))/2**37
def pgf_tail(q):
    stay,flip=(1+q)/2,(1-q)/2
    a,b=[R(1,2),0],[0,R(1,2)]
    for i in range(36):
        a,b=[stay*x+flip*y for x,y in zip(a,b)]+[0],[0]+[flip*x+stay*y for x,y in zip(a,b)]
    return sum(x+y for k,(x,y) in enumerate(zip(a,b)) if tail(37,k))
def require(name,prop):
    check(name,1 if prop else 0,1)
lo,hi=R(27447458,10**9),R(27447459,10**9)
for q in [lo,hi,R(35,1000),R(1,25),R(45,1000)]:
    check("37 two derivations at "+str(q),p37(q),pgf_tail(q))
require("37 inverse bracket",p37(lo)<R(1,5)<p37(hi))
require("37 reported lower endpoint above target",p37(R(35,1000))>R(1,5))
require("37 model probability at 4 percent",R(20569,100000)<p37(R(1,25))<R(20570,100000))
# q=t/(1+t), so sign of derivative equals sign of (1+t)*N'-36*N
N=s.Poly(sum(w*(1+2*r)**(36-h) for h,w in enumerate(W)),r)
D=N.diff()*s.Poly(1+r,r)-36*N
check("37 derivative numerator degree",D.degree(),35)
check("37 positive derivative coefficients",sum(1 for c in D.all_coeffs() if c>0),36)
check("37 smallest coefficient",min(D.all_coeffs()),60740755200)
check("37 continuity at full persistence",p37(s.Integer(1)),1)
# Results section extends the particle-count range beyond the methods example.
tails={}
for size in range(10,101):
    tails[size]=[sum(count(size,k,h) for k in range(size+1) if tail(size,k)) for h in range(size)]
mismatch=0
seen=0
for j in range(51):
    stay,flip=50+j,50-j
    a,b=[1,0],[0,1]
    for size in range(2,101):
        a,b=[stay*x+flip*y for x,y in zip(a,b)]+[0],[0]+[flip*x+stay*y for x,y in zip(a,b)]
        if size<10: continue
        raw=sum(x+y for k,(x,y) in enumerate(zip(a,b)) if tail(size,k))
        explicit=sum(w*stay**(size-1-h)*flip**h for h,w in enumerate(tails[size]))
        mismatch+=abs(raw-explicit)+abs(sum(a+b)-2*100**(size-1))
        seen+=1
check("all sizes 10 through 100, all 51 levels",seen,4641)
check("all size-grid residuals incl mass",mismatch)

payload = dict(problem_id='stochastic-asymmetric-repartition-lytic-mach-7554elife62691', tool='SymPy', verified=True,
               source_sha256='3eaf2f7cff8b040f8b127c5027dcd8a4899ae1214fd5cff08d281347cfa334c8', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
