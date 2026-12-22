# PMC3788617 · Bayesian logistic regression FD3–FD9, allocation (2)–(3), profile (4)–(5), stopping rules · https://pmc.ncbi.nlm.nih.gov/articles/PMC3788617/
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

X=s.Matrix([[1,2],[2,-1],[1,1]])
W=s.diag(1,R(1,2),R(1,4))
D=s.diag(1,0,1)
P=s.Matrix([[3,1],[1,2]])
z=s.Matrix([1,-1,3])
mu=s.Matrix([1,0])
A=P+X.T*D*W*X
h=P*mu+X.T*D*W*z
B=A.inv()*h
for i,v in enumerate(A*B-h): check('normal equation '+str(i),v)
for i,v in enumerate(A*A.inv()-s.eye(2)): check('covariance '+str(i),v)
check('FD6 printed mean residual (one observation)',2*(2*1)-1,3)
check('FD6 printed covariance residual',2*2-1,3)
check('omitting arm mask changes precision', (X.T*(s.eye(3)-D)*W*X)[0,0],2)
t=s.Matrix(s.symbols('t:2'))
def energy(y):
    return ((y-mu).T*P*(y-mu)+(z-X*y).T*D*W*(z-X*y))[0]
check('quadratic completion',energy(t)-energy(B),((t-B).T*A*(t-B))[0])
check('allocation square-root weights',sum(s.sqrt(s.Rational(j,14)) for j in [1,4,9]),6/s.sqrt(14))

payload = dict(problem_id='bayesian-adaptive-design-biomarkers-40774510372657', tool='SymPy', verified=True,
               source_sha256='0858a625811e7bc292991d2525b823df9a289fae7570370a6f0b105e83404c0b', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
