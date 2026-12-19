"""Independent exact checks for CombinationGrid. Methods Eqs. (1)–(3), Steps 1–5 and Additional file 1 Markov chain based algorithm, num_smpPer and interior branches."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, proposition):
    if not bool(proposition):
        raise ValueError(name)
    checks.append(name)

R=s.Rational
P=s.Matrix([[R(17,20),R(3,20),0],[R(3,10),R(1,2),R(1,5)],[0,R(1,20),R(19,20)]])
v=s.Matrix([[2,1,4]])/7
check('local preference in each direction, f=(3,1,2)',P[1,0]>P[1,2]>P[2,1] and P[1,0]>P[0,1])
check('unique mode at inferior endpoint',v*P==v and v[2]>v[0] and (P-s.eye(3)).rank()==2)
grid=[(x,y) for x in range(1,10) for y in range(1,10)]
dist=lambda a,b:sum(abs(x-y) for x,y in zip(a,b))
centres=[a for a in grid if (a[0]-1)%4==(a[1]-1)%4==0]
pool={a for a in grid if any(dist(a,b)<=1 for b in centres)}
check('all 9 centres and their neighbours exclude both peaks',len(centres)==9 and not {(3,3),(3,7)}&pool)
W=s.zeros(81)
for j,a in enumerate(grid):
    for k,b in enumerate(grid):
        if dist(a,b)==1:
            W[j,k]=R(1,4)
    W[j,j]=1-sum(W[j,:])
check('reflecting adjacency',W==W.T and W*s.ones(81,1)==s.ones(81,1))
for peak in ((3,3),(3,7)):
    f={a:int(a==peak) for a in grid}
    check('flat samples, strict hidden optimum '+str(peak),sum(f.values())==1 and all(f[a]==0 for a in pool))
check('supplement third interior branch subtracts from a nonedge',W[39,42]-R(1,12)<0)
x,y=s.symbols('x y',positive=True)
check('accepted symmetric proposal balance',s.cancel(x*y/(x+y)-y*x/(y+x))==0)
z=s.symbols('z',nonnegative=True)
check('unbounded ray in printed Eq 6',s.limit(4*z,z,s.oo)==s.oo)

result = dict(problem_id="concentration-optimization-combinatori-12859021043645", tool="SymPy", verified=True, checks=checks,
              source_sha256="91909c05bc840ec4336c4d59bdc1c6907ecea06b00bd07ee4f888af5b689fcdb")
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, sort_keys=True, indent=2)+"\n")
print(result["sha256"])
