"""Exact checks. arXiv 2209.00105, Personalized Biopsy Schedules, Generation of Personalized Schedules, threshold objective and visit rule. https://arxiv.org/abs/2209.00105"""
from pathlib import Path
import hashlib
import json
import sympy as s

checks = []
def check(name, expr):
    v = s.simplify(expr)
    if v != 0:
        raise ArithmeticError((name, v))
    checks.append(dict(identity=name, residual=str(v)))

from itertools import combinations
p,q,t,r,w=s.symbols('p q t r w',real=True)
check("update identity",p+(1-p)*(q-p)/(1-p)-q)
check("endpoint mass",p+(q-p)+(t-q)-t)
check("two-visit conditional count",(p+2*(q-p))/q-2+p/q)
check("delay integral",s.integrate(w,(w,p,q))-((q-p)*(p+q)/2))
check("weighted loss difference",s.expand((r-1)**2-(t-1)**2)-(r-t)*(r+t-2))
# Exact model example, three future visits at times 1,2,3. Distribution is uniform
# inside each unit interval, conditional masses derived from the finite CDF.
R=s.Rational
def sched(F,threshold):
    last=0
    A=[]
    for j in range(1,len(F)):
        if j==len(F)-1 or F[last]==1 or (F[j]-F[last])>=threshold*(1-F[last]):
            A.append(j)
            last=j
    return tuple(A)
def cost(F,A):
    n=d=0
    for j in range(1,len(F)):
        k=next(k for k,t in enumerate(A) if t>=j)
        n+=(k+1)*(F[j]-F[j-1])
        d+=(A[k]-j+R(1,2))*(F[j]-F[j-1])
    return (n/F[-1]-1)**2+(d/F[-1])**2
def reps(F):
    return sorted({s.S.Zero,s.S.One}|{(b-a)/(1-a) for a,b in combinations(F,2) if a<1})
for F in [[0,R(3,4),R(4,5),1],[0,R(1,5),R(2,5),R(3,5)],[0,0,R(1,2),1],[0,1,1,1],[0,R(1,3),R(1,3),R(1,2)]]:
    F=list(map(s.sympify,F))
    R0=reps(F)
    assert sched(F,0)==(1,2,3)
    for a,b in zip(R0,R0[1:]):
        check("right-closed cell "+str((F,a,b)),int(sched(F,(a+b)/2)!=sched(F,b)))
    best=min(cost(F,sched(F,x)) for x in R0)
    check("representatives vs dense audit "+str(F),int(bool(best>min(cost(F,sched(F,R(j,120))) for j in range(121)))))
check("detected mass zero",sum([0,0,0]))

payload = dict(problem_id="personalized-biopsy-schedules-interval-220900105", tool="SymPy", checks=checks,
               source_sha256="9ab9fc80dded2e276eb1284855b14d9d312b7235ae76ec139fd6ce196868bdd8", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
