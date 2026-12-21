# arXiv:1107.0900, Modeling framework, S1/S2, General observations, Structural properties, Observations 1–2 and building blocks figure
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

from itertools import product
def fig(row,i,s):
    a=row[i]
    if s==1:
        b,c=[row[j] for j in range(3) if j!=i]
        return b<=0 and c<=0 and (a==1 or b==c==-1)
    if i==0:return a==1 and max(row[1:])<=0
    return row[3-i]<=0 and (a==1 or (row[0]==1 and row[3-i]==-1))
def faces(row,i,T):
    hi=[z for z in T if z[i]]
    lo=[z for z in T if not z[i]]
    return all(all(z[j] or a!=1 for j,a in enumerate(row)) for z in hi) and all(any(a*(z[j]-w[j])>0 for j,a in enumerate(row)) for z in hi for w in lo)
V=list(product([-1,0,1],repeat=3))
T1=[(1,0,0),(0,1,0),(0,0,1)]
T2=[(0,0,0),(1,1,0),(1,0,1)]
for s,T in enumerate([T1,T2],1):
    for i in range(3):
        verify('face and diagram '+str((s,i)),all(faces(x,i,T)==fig(x,i,s) for x in V),sum(fig(x,i,s) for x in V))
def conn(M):return all(any(M[i][j] or M[j][i] for j in range(3) if j!=i) for i in range(3))
C=[M for M in product(V,repeat=3) if conn(M)]
verify('connected',len(C)==19008,len(C))
for s,num in [(1,206),(2,242)]:
    cnt=sum(all(fig(x,i,s) for i,x in enumerate(M)) for M in C)
    verify('pattern '+str(s),cnt==num,cnt)
B=((1,0,0),(1,1,0),(1,0,1))
verify('Observation 2 first S1 label',conn(B) and all(fig(x,i,2) for i,x in enumerate(B)) and not all(fig(x,i,1) for i,x in enumerate(B)),B)

payload = dict(problem_id='structural-requirements-discrimination-cell-di-11070900', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "4ccc6283219e08fdd96f5ba965b09403d0598d731117e6152eea63d402e25ad1"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
