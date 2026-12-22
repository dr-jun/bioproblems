# PMC5792025 · Eqs. (1)–(12), Table 1 and adjusted sensitivity analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC5792025/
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

X=s.Matrix([[int(i==j) for j in range(3)] for i in (0,1,0,2,2,1)])
b=s.Matrix([0,-1,0,-1,-1,0])
P=X*(X.T*X).inv()*X.T
A=P-s.ones(6,6)/6
B=s.eye(6)-P
for k,M in [('between',A*A-A),('within',B*B-B),('orthogonality',A*B)]:
 check(k,sum(x*x for x in M))
check('numerator rank',A.rank(),2)
check('denominator rank',B.rank(),3)
check('between length',b.dot(A*b),1)
check('residual length',b.dot(B*b),R(1,2))
check('sigma two noncentrality',b.dot(A*b)/4,R(1,4))
check('correct F scale',(b.dot(A*b)/2)/(b.dot(B*b)/3),3)
check('uncorrected ratio',b.dot(A*b)/b.dot(B*b),2)
check('adjusted rank',X.row_join(b).rank(),4)
check('total centered length',b.dot(b)-(sum(b))**2/6,R(3,2))

payload = dict(problem_id='impact-selection-bias-randomized-nalpone0192065', tool='SymPy', verified=True,
               source_sha256='e86a42a5c09f7e9c6c2bd8d7f659c03b6accafbea8d5947e911009db6acd5c37', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
