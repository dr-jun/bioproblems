"""Deterministic Models, eqs:systemLV, ctr:lvPhase2, ctr:lvPhase3, eq:inclinacaoLvBio, eq:systemRep, Cycle stability conjecture and Moran process discussion. https://arxiv.org/src/2409.06867"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

R=s.Rational
h=s.symbols("h",positive=True)
one=s.ones(2,1)
A=s.Matrix([[1,1],[R(7,3),1]])
B=s.Matrix([[2,2],[R(7,3),1]])
C=s.Matrix([[6,4],[R(13,3),5]])
U=s.diag(1,0)
M=[A,B,C]
v=[s.Matrix([1,1]),s.Matrix([-R(1,2),1]),s.Matrix([-R(1,2),-2])]
r=[m*one+w for m,w in zip(M,v)]
inter=[[r[i][j]/M[i][j,k] for j in range(2) for k in range(2)] for i in range(3)]
check('phase two nullclines and response',inter[1][0]<inter[1][2] and inter[1][1]<inter[1][3] and inter[1][0]<inter[0][0] and B[1,:]==A[1,:] and A[0,1]/A[0,0]==B[0,1]/B[0,0])
check('phase three axes',all(inter[2][k]<min(inter[0][k%2],inter[0][2+k%2]) for k in range(4)))
check('strict slopes',v[0][1]/v[0][0]<v[2][1]/v[2][0] and all(x>0 for x in v[0]) and all(x<0 for x in v[2]))
offset=s.zeros(2,1)
g=s.zeros(2,1)
D=S=s.zeros(2)
for m,w in zip(M,v):
    center=offset+w/2
    g+=m*center
    D+=m*(S+m/2-s.diag(*center))
    S+=m
    offset+=w
check('zeroth closure',offset==s.zeros(2,1))
check('IFT first correction',g==11*one)
check('average',S==s.Matrix([[9,7],[9,7]]) and (S+h*U).det()==7*h)
D-=U
check('second return coefficient',D==s.Matrix([[R(143,2),R(97,2)],[R(200,3),45]]))
check('opposite stability sign',s.expand((h*S-h**2*D).det()).coeff(h,3)==-R(7,3))
# Independent Taylor composition in log coordinates, differentiated at zero
x,y=s.symbols('x y')
z=s.Matrix([x,y])
E=s.Matrix([s.exp(x),s.exp(y)])
f=s.zeros(2,1)
g2=s.zeros(2,1)
for m,r0 in zip(M,r):
    field=r0-m*E
    g2+=field.jacobian(z)*(f+field/2)
    f+=field
g2+=11*one+U*(one-E)
check('Taylor fixed point and differential',g2.subs({x:0,y:0})==s.zeros(2,1) and g2.jacobian(z).subs({x:0,y:0})==D)
check('small cycle durations Jacobian',s.Matrix.hstack(v[1],v[2]).det()==R(3,2))

result=dict(problem_id="design-stability-cancer-adaptive-240906867",tool="SymPy",verified=True,checks=checks,source_sha256="72e55f3353c946e53903327790d93f086cfd6601ffb3f072d97349389380d118")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
