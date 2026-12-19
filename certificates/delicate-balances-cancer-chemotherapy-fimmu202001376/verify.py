"""Independent exact checks for ImmuneBalance. Model (1)–(5), (6)–(10), Results on scheduling and drug resistance."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, proposition):
    if not bool(proposition):
        raise ValueError(name)
    checks.append(name)

r,j,k,L,g,y,q,D,I,X,A,B,a,T,e,C,h,m=s.symbols('r j k L g y q D I X A B a T e C h m',positive=True)
R=r*y*(j+k*y)*(L+g*y)
check('strict balance',s.diff(R,y).is_positive and s.diff(R,L).is_positive)
check('clearance inversion',s.simplify((C*h/(m+C))*m/(h-C*h/(m+C))-C)==0)
J=s.Matrix([[-A,0,-k*X],[1,-B,-g*I],[0,q,-D]])
p=J.charpoly()
check('immune block cubic',p.all_coeffs()==[1,A+B+D,A*B+A*D+B*D+I*g*q,A*B*D+A*I*g*q+X*k*q])
check('feedback margin',s.expand((A*B*D-X*k*q).subs({A:j+k*y,X:I*B,q:D*y/I}))==B*D*j)
V=J.row_join(s.Matrix([0,-e*I,0])).col_join(s.Matrix([[0,-T*h,0,a]]))
check('positive tumour eigenvalue by sign at zero',s.expand(V.det()).is_negative)

result = dict(problem_id="delicate-balances-cancer-chemotherapy-fimmu202001376", tool="SymPy", verified=True, checks=checks,
              source_sha256="c97d75970b79c47b32e23f41130736ec07573838db6af3037314a36555c95dd4")
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, sort_keys=True, indent=2)+"\n")
print(result["sha256"])
