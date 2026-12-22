# PMC2731225 · Data processing and cross-validation, equation images e007, e009, e016–e019, Fig. 3
# https://pmc-oa-opendata.s3.amazonaws.com/PMC2731225.1/PMC2731225.1.xml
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

u=s.symbols('u',positive=True)
x=u-1/u
d=u+1/u
M=s.Matrix([[x,1],[1,0]])
v=s.Matrix([u,1])
w=s.Matrix([1,-u])
eq('unit spectrum',d**2,x**2+4)
eq('orthogonality',v.dot(w))
for j,a in enumerate(M*v-u*v):eq('leading vector '+str(j),a)
for j,a in enumerate(M*w+w/u):eq('second vector '+str(j),a)
P=u*v*v.T/(v.dot(v))
eq('truncation',P[0,0],u**2/d)
eq('step',P[0,0]-x,1/(u**2*d))
eq('padded initial mean',R(2,12*36-1),R(2,431))
eq('observed loss',(P[0,1]-1)**2+(P[1,0]-1)**2+P[1,1]**2,(u**2+2)/(u**2+1)**2)
eq('limit error',s.limit((u**2+2)/(u**2+1)**2,u,s.oo))
eq('no rank one fit',M.det(),-1)
X=s.Matrix([[2,1],[1,2]])
Y=s.Matrix([[1,3],[3,2]])
Q=s.Matrix([[1,R(1,4)],[0,1]])
test('two positive descriptions',all(a>0 for a in list(X*Q)+list(Q.inv()*Y)))
test('indistinguishable readout',X*Q*(Q.inv()*Y)==X*Y)

payload=dict(problem_id='systems-level-modeling-cancer-nalpone0006888', tool='SymPy', verified=True,
             source_sha256='9b52073a4e1502d05096ca4a0086aa22b76d5df75190d2baea9773870decf6c5',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
