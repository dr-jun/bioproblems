# arXiv:2502.09392v3 · Theorem 1, Eqs 9–19, bioRxiv v3 p. 15 and arXiv v3 final Euler comparison · https://arxiv.org/src/2502.09392v3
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

S,B,X,Y,u,h,l,t=s.symbols('S B X Y u h l t')
a=2-6*t
def field(x,y,v):
    return s.Matrix([((1-x-l*y)*(1-2*v)-R(1,4))*x,(R(3,4)-l*x-y)*y])
x,y=S+X,B-Y
F=field(x,y,u)
G=field(S,B,1)
w=X-a*Y
A=x+l*y-R(5,4)+S-a*l*B
C=R(3,4)-l*x-y+B*(l*a-1)
D=6+a*((1+l)*(x+y)-2)+S*(a-l)-a*B*(l*a-1)
check("cooperative w",F[0]-G[0]+6*Y-a*(G[1]-F[1]),A*w+D*Y+2*(1-u)*(1-x-l*y)*x)
check("cooperative z",G[1]-F[1],l*B*w+C*Y)
s0,b0=R(1,20),R(1,5)
for j in [1,2]:
    f=field(s0,b0,0).subs(l,j)
    check(f"off S {j}",f[0],(14-4*j)*R(1,400))
    check(f"off R {j}",f[1],(11-j)*R(1,100))
    check(f"burden {j}",(1+R(1,100))*(s0+b0),R(101,400))
    check(f"first variation {j}",sum(f)-sum(G.subs({S:s0,B:b0,l:j})),(19-4*j)*R(1,200))
check("barrier lower",6-4-R(13,50)-6*R(13,50),R(9,50))
check("growth lower",R(1,5)*(R(3,4)-R(101,400)-R(1,20))-R(5,4)*R(1,20),R(27,1000))
check("threshold slack",R(1,4)+R(27,10000)-R(101,400),R(1,5000))
a1=s.Matrix([S,B])
max2=a1+h*G
off2=a1+h*field(S,B,0)
def step(z):return z+h*field(z[0],z[1],1)
check("two step difference slope",s.diff(sum(step(max2)-step(off2)),h).subs(h,0),-2*(1-S-l*B)*S)

payload = dict(problem_id='conditional-success-adaptive-therapy-role-20250213638061', tool='SymPy', verified=True,
               source_sha256='04620206b6ad5fe3ee2178c81d5f43519533646dee428139424cf14a8420182e', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
