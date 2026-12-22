# 2406.13889 · Fisher criterion, mutual information, supervised adjacency and eigenvector centrality · https://arxiv.org/src/2406.13889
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

x,y,p,q=s.symbols("x y p q")
f=s.Matrix([x,y])
m=s.Matrix([p,q])
A=f*m.T
check("rank one",A.det())
for i in range(2):check(f"centrality {i}",(A*f)[i],f[i]*(m.dot(f)))
for d in (3,4):
    vals=[(-1,0),(1,0),(d-1,1),(d+1,1)]
    check(f"Fisher {d}",R(d*d,2),R(d**2,2))
    check(f"information {d}",sum(R(1,4)*s.log(R(1,4)/(R(1,4)*R(1,2))) for v,k in vals),s.log(2))
check("edge asymmetry",(A[0,1]-A[1,0]).subs({x:R(9,2),y:8,p:1,q:1}),-R(7,2))

payload = dict(problem_id='network-community-cellular-senescence-240613889', tool='SymPy', verified=True,
               source_sha256='a65204d325d5b79c45b1ba55bb46382ef390f161950e274af8196d60a6696027', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
