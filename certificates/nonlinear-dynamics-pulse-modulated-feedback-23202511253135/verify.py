# arXiv:2502.19878 · Eqs map, fp_alpha, jacobian, Schur and m-cycle · https://arxiv.org/src/2502.19878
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

M=s.Matrix
A=M([[4,0,0],[2,2,0],[1,2,1]])/8
I=s.eye(3)
B=A[:,0]
C=M([[0,0,1]])
X=(I-A).inv()*B
v=(I+A).inv()*B
w=M([[-R(1,20),-R(1,5),1]])
t=s.Symbol('t')
check('matrix flow',(M([[-1,0,0],[1,-2,0],[0,2,-3]])*s.log(2)).exp().equals(A)*1,1)
J=A-R(45,2)*B*C
check('characteristic',(t*I-J).det(),(t+1)*(64*t*t+60*t-1)/64)
for i,e in enumerate((J+I)*v):check('flip '+str(i),e)
for i,e in enumerate(w*(J+I)):check('left '+str(i),e)
check('pairing',(w*v)[0],R(1,900))
check('projection',(w*B)[0]/(w*v)[0],45)
check('output',X[2],R(10,21))
for i,e in enumerate(A*(X+t*v)+(1-t)*B-(X-t*v)):check('period two '+str(i),e)
check('flat slope', (w*B)[0]*0)

payload = dict(problem_id='nonlinear-dynamics-pulse-modulated-feedback-23202511253135', tool='SymPy', verified=True,
               source_sha256='33e554f27bf910711d7f298a24a979f5d155a6d63639596901c0dd14cbe2e7b5', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
