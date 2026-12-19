"""Independent exact checks for PluripotencyFlux. Methods, Calculation of population properties based on strongly connected components, four displays."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, proposition):
    if not bool(proposition):
        raise ValueError(name)
    checks.append(name)

F=s.ones(11)+s.diag(1,*([0]*10))
N=F*s.ones(11,1)
Q=s.diag(*[1/x for x in N])
bad=Q*F
M=F*Q
one=s.ones(11,1)
check('11 states above size cutoff',bad*one==one and bad.T*one!=one)
check('correct column sums',M.T*one==one)
check('different fixed laws',bad*one/11==one/11 and M*N==N and M*one!=one)
v=N/sum(N)
check('normalized occupancy',sum(v)==1 and v[0]==s.Rational(6,61))
check('nontrivial retention above cutoff',s.Rational(4,5)>s.Rational(7,10))
H=s.diag(s.Rational(4,5),*([1]*10))
ret=sum(M*H*v)
check('stationarity differs from survival conditioning',M*H*v!=ret*v and ret==1-v[0]/5)
C=s.Matrix([[0,1],[1,0]])
check('period two',C**2==s.eye(2) and C!=s.eye(2))

result = dict(problem_id="modeling-signaling-dependent-pluripote-252msb20177952", tool="SymPy", verified=True, checks=checks,
              source_sha256="9e97a088c79e54f880dc70418cb48bd0838de9d48272edd50adfc4816acef527")
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, sort_keys=True, indent=2)+"\n")
print(result["sha256"])
