# PMC8305788 · §§2.2–2.4, modified GeneRank Eq. (1) · https://pmc.ncbi.nlm.nih.gov/articles/PMC8305788/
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

d,a,b,c=s.symbols('d a b c',positive=True)
W=s.Matrix([[0,1,1],[1,0,0],[1,0,0]])
W[2,0]=0; W[2,1]=1
row=W*s.ones(3,1)
col=W.T*s.ones(3,1)
B=W.T*s.diag(*[1/r for r in row])
X=W.T*s.diag(*[1/r for r in col])
f=s.Matrix([a,b,c])
r=(1-d)*(s.eye(3)-d*B).inv()*f
for i in range(3):
    check('restart component '+str(i),(r-d*B*r-(1-d)*f)[i],0)
    check('column '+str(i),sum(B[:,i]),1)
check('incoming denominator first',sum(X[:,0]),2)
check('incoming denominator second',sum(X[:,1]),R(1,2))
check('conservation',sum(r),a+b+c)
check('stopping 0.85',R(85,15)/100000,R(17,300000))
check('stopping 0.30',R(30,70)/100000,R(3,700000))

payload = dict(problem_id='systems-pharmacology-based-precision-ancers13143586', tool='SymPy', verified=True,
               source_sha256='e3122d1ea3257d359a7cff56d1e6d020180cb8b567ec52f615241ba58bc3e11f', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
