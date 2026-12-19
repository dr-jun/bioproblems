"""Algebraic verification. Figures 1–2 and equations 1–5"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = {}
Q = s.Rational

def check(name, value):
    if not bool(value) or name in checks:
        raise ValueError(name)
    checks[name] = True

def zero(name, expr):
    check(name, s.cancel(expr) == 0)

edges=[[1,2,3,4,5,6,7,8,9],[0,2,4,5,8,9,10],[0,1,5,8,10],[0,4,5,10],
       [0,1,3,5,7,8,9,10],[0,1,2,3,4,6,8,9,10],[0,5,8,9,10],[0,10],
       [0,1,4,5,6,9,10],[0,4,10],[0]]
M=s.Matrix(11,11,lambda i,j:Q(int(i in edges[j]),len(edges[j])))
v=s.Matrix([6120882,1765120,1189500,1244560,2457760,2315178,1220000,987318,1978620,2023380,3060441])
check('all columns',s.ones(1,11)*M==s.ones(1,11))
check('not rows',sum(M[0,:])>1)
check('Perron',M*v==v and sum(v)==24362759 and min(v)>0)
check('simplicity',(M-s.eye(11)).rank()==10)
check('minorization',min((M**3)[0,:])>=Q(1,729))
check('rounded column',9*Q(1111,10000)!=1)
check('toy P',s.Matrix([[0,Q(1,3),Q(1,3),Q(1,3),0],[Q(1,2),0,0,0,Q(1,2)],[Q(1,3),0,0,Q(1,3),Q(1,3)],[Q(1,2),0,0,0,Q(1,2)],[1,0,0,0,0]]).T*s.Matrix([18,6,6,8,9])==s.Matrix([18,6,6,8,9]))
check('toy X',[Q(i,20) for i in [6,6,8]]==[Q(3,10),Q(3,10),Q(2,5)])
check('reducible convergence',s.Matrix([[1,0],[1,0]])**2==s.Matrix([[1,0],[1,0]]))
for i,m in enumerate([7078,2041,1376,1439,2842,2677,1411,1142,2288,2340,3539]):
    check('eq4 '+str(i),(2*m-1)**2*v.dot(v)<(20000*v[i])**2<(2*m+1)**2*v.dot(v))
S=sum(v[1:-1])
for i,m in enumerate([1163,784,820,1619,1525,804,650,1303,1333],1):
    check('eq5 '+str(i),(2*m-1)*S<20000*v[i]<(2*m+1)*S)
check('second',sum(int(bool(z>v[5])) for z in v[1:-1])==1 and 9*v[5]>S)

out = dict(problem_id='mathematical-model-dynamic-protein-11552013358980', tool='SymPy', checks=checks, verified=True,
           source_sha256='f56c04d1413b42f223dfb4ef154082874c7788644453e9911f4f44d3617fffdb', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
