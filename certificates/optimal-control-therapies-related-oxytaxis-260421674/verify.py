# 2604.21674 · State system, Theorems on existence and first order conditions, §§3–4, parameter table
# https://arxiv.org/src/2604.21674
import hashlib, json
from pathlib import Path
import sympy as s
R=s.Rational
checks=[]
def eq(label,lhs,rhs=0):
    if s.simplify(lhs-rhs) != 0:
        raise AssertionError((label,lhs,rhs))
    checks.append(dict(name=label,ok=True,value=str(lhs)))
def test(label,prop,value=True):
    if not prop:
        raise AssertionError(label)
    checks.append(dict(name=label,ok=True,value=str(value)))

u,z,k,A,C,S,P,Q,r,rp,al,H,b,K,L,du,dz,dc,ds=s.symbols('u z k A C S P Q r rp al H b K L du dz dc ds')
F=r*u*(al-u)-K*z*C*u
G=H*(b-z)-A*u*z/(k+z)+(1-S)*L*u
J=s.Matrix([F,G]).jacobian([u,z,C,S])
J[0,1]+=rp*u*(al-u)
T=J.T*s.Matrix([P,Q])
eq('transpose 1',T[0],P*(r*(al-2*u)-K*z*C)+Q*(-A*z/(k+z)+(1-S)*L))
eq('transpose 2',T[1],P*(rp*u*(al-u)-K*u*C)-Q*(H+A*k*u/(k+z)**2))
eq('chemotherapy switch',T[2],-K*z*u*P)
eq('antiangiogenic switch',T[3],-L*u*Q)
D=s.Matrix([du,dz,dc,ds])
eq('full dual pairing',(J*D).dot(s.Matrix([P,Q])),D.dot(T))
eq('missing factor',-s.diff(G,z)-H-A*u/(k+z)**2,A*u*(k-1)/(k+z)**2)
eq('normalized proof',(-s.diff(G,z)-H-A*u/(k+z)**2).subs(k,1))
eq('table k=0.1',(-s.diff(G,z)-H).subs({k:R(1,10),A:1,u:1,z:1}),R(10,121))
eq('theorem k=0.1',(A*u/(k+z)**2).subs({k:R(1,10),A:1,u:1,z:1}),R(100,121))
# Global linearized solution with a partial tie on a set of positive measure.
g=[-4,-2,-2,3]
w=[1,2,1,2]
candidate=[1,R(1,3),R(1,3),0]
eq('budget saturated',sum(a*b for a,b in zip(w,candidate)),2)
eq('dual value',sum(a*b*c for a,b,c in zip(w,g,candidate)),sum(a*min(b+2,0) for a,b in zip(w,g))-4)
a0,w=s.symbols('a0 w')
eq('nonnegative lower bound gap',w*(z+a0*(1-z))-w*a0,w*z*(1-a0))
eq('no positive uniform lower bound at b=0',(w*(z+a0*(1-z))).subs({a0:0,z:0}))

payload=dict(problem_id='optimal-control-therapies-related-oxytaxis-260421674', tool='SymPy', verified=True,
             source_sha256='4d63c21e85d624a4ef2d7d346a6ec8032e4a5b51286acd3910a01a86b669c577',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
