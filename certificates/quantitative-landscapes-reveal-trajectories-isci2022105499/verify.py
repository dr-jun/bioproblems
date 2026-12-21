# PMC9678737 · Fig. 1C–F, STAR Methods Eqs. 1–3, transition action and probability · https://pmc.ncbi.nlm.nih.gov/articles/PMC9678737/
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

from itertools import permutations
# Table 2: U, N, M, T. Each row gives the origin, not the destination.
P=s.Matrix([[0,4529,2732,2739],[4482,0,2756,2762],[2021,2554,0,5425],[1988,2570,5442,0]])/10000
for j in range(4):check('row '+str(j),sum(P.row(j)),1)
paths=[]
for k in range(3):
    for middle in permutations([1,3],k):
        route=(2,)+middle+(0,)
        paths.append((s.prod(P[i,j] for i,j in zip(route,route[1:])),route))
assert [v[1] for v in sorted(paths,reverse=True)]==[(2,0),(2,1,0),(2,3,0),(2,3,1,0),(2,1,3,0)]
for v,path in paths:check('route '+str(path),v,s.prod(P[i,j] for i,j in zip(path,path[1:])))
Q=P[1:,1:]
check('three transitions first arrival',(Q**2*P[1:,0])[1],sum(P[2,i]*P[i,j]*P[j,0] for i in [1,3] for j in [1,2,3]))
U=(s.eye(3)-Q).inv()
check('eventual hitting',(U*P[1:,0])[1],1)
mean=U*s.ones(3,1)
check('mean hitting time from M',mean[1],1+(Q*mean)[1])
a,b,c,d,e,f=s.symbols('a b c d e f',positive=True)
z=(a+b+c)*(d+e+f)-b*e
x=(c*(d+e+f)+b*f)/z
y=(f*(a+b+c)+e*c)/z
check('T before return',(a+b+c)*x,c+b*y)
check('N before return',(d+e+f)*y,f+e*x)
A=s.Matrix([[-1,1],[0,-1]])
S=s.Matrix([[R(3,2),R(1,2)],[R(1,2),1]])
check('independent noise can induce covariance',sum(v*v for v in A*S+S*A.T+2*s.eye(2)))

payload = dict(problem_id='quantitative-landscapes-reveal-trajectories-isci2022105499', tool='SymPy', verified=True,
               source_sha256='badefb3e0ef3f822f9145c84bb2b96f3d00771aa61cc1d08be9096e5fd5b9ead', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
