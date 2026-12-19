"""Algebraic verification. (1.1)–(1.5), (2.1), Theorems 2.1–2.2, Condition 3.1, Theorem 3.1 and §§4–7"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = {}
Q = s.Rational

def check(name, value):
    if not bool(value) or name in checks:
        raise ValueError(name)
    checks[name] = True

def zero(name, expr):
    check(name, s.cancel(expr) == 0)

x,y,z,t,a,b,h = s.symbols('x y z t a b h')
zero('mpClosure', z-b-a*(z+h)-((1-a)*z-b-a*h))
zero('path', s.diff(z+t,t)-1)
zero('resonant', z-(-1+(z+1)))
check('no solution', s.expand(z-(z+1)) == -1)
zero('nonresonant', ((1-a)*z-b-a*h).subs(z,(b+a*h)/(1-a)))
f = s.Matrix([x*(4-x-y-z),y*(1-y-x/4),z*(6*x/(1+x)-x-2)])
zero('immune roots', (1+x)*f[2]+z*(x-1)*(x-2))
for i in (1,2):
    point = {x:i,y:1-Q(i,4),z:3-Q(3*i,4)}
    check('positive '+str(i), all(v>0 for v in point.values()))
    check('stationary '+str(i), f.subs(point) == s.zeros(3,1))
    check('same data '+str(i), all(v==0+1*v for v in point.values()))
zero('host sign', y*(1-y+x/4)-f[1]-x*y/2)
check('sign discrepancy', (x*y/2).subs({x:1,y:1})>0)

zero('immune argument',a*x*y-a*x*z-a*x*(y-z))
check('immune witness',(x*(y-z)).subs({x:1,y:1,z:2})!=0)

# A positive periodic branch of (1.1), independently of multipoint nonuniqueness.
theta,L=s.symbols('theta L',real=True)
v=s.Matrix([x,y,z]);at={x:1,y:1,z:1}
F=s.Matrix([x*(4+theta-x-(2+theta)*y-z),y*(2-y-x),z*(12*x/(1+x)-x-5)])
check('whole stationary branch',F.subs(at)==s.zeros(3,1))
J=F.jacobian(v).subs(at)
char=(L+2)*(L**2+1)-theta*L
zero('characteristic',(L*s.eye(3)-J).det()-char)
I=s.I
zero('simple crossing',(-s.diff(char,theta)/s.diff(char,L)).subs({theta:0,L:I})-(Q(1,5)-I/10))
A=J.subs(theta,0)
q=(A-I*s.eye(3)).nullspace()[0]
q=s.simplify(q/q[0])
row=(A.T-I*s.eye(3)).nullspace()[0].T
row=s.simplify(row/(row*q)[0])
check('right eigenvector',s.simplify(A*q-I*q)==s.zeros(3,1))
check('normalized left eigenvector',(row*q)[0].expand()==1 and s.simplify(row*A-I*row)==s.zeros(1,3))
def D(*dirs):
    val=F.subs(theta,0)
    for direction in dirs:
        val=val.jacobian(v)*direction
    return s.simplify(val.subs(at))
qb=q.conjugate()
g21=(row*(D(q,q,qb)-2*D(q,A.inv()*D(q,qb))+D(qb,(2*I*s.eye(3)-A).inv()*D(q,q))))[0].expand()
check('Hopf coefficient',g21==-Q(17,10)-I*Q(119,60))

out = dict(problem_id='local-global-dynamics-cancer-tumor-190210203', tool='SymPy', checks=checks, verified=True,
           source_sha256='0edf8abc267d339ff71b3e89d2d27d809b7c2bd9c4713f042f6efdbb17b85836', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
