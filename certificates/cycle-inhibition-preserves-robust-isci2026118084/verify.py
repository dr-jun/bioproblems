# PMC13756060 · STAR Methods, Equations 1–8 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13756060/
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

p,q,r,x,y,z,d,k=s.symbols('p q r x y z d k',positive=True)
g,h,j=s.symbols('g h j',real=True)
A=s.Matrix(3,3,lambda i,l:s.Symbol('w'+str(i)+str(l)))
X=s.Matrix([x,y,z]);u=s.Matrix([g,h,j])
def move(t):return A.T*t-s.diag(*(A*s.ones(3,1)))*t
N=sum(X)
V=X/N
M=s.diag(*u)*X+move(X)
check('transition cancellation',sum(move(X)))
check('total mass',sum(M),u.dot(X))
for i in range(3):
    val=M[i]/N-X[i]*sum(M)/N**2
    check('quotient rule '+str(i),val,V[i]*(u[i]-u.dot(V))+move(V)[i])
    check('growth shift '+str(i),val.subs({g:g+d,h:h+d,j:j+d},simultaneous=True),val)
check('rank-one determinant',(x*p)*(y*q)-(x*q)*(y*p))
check('time scale ambiguity',(x*k)*(p/k),x*p)
check('period ratio',(2*s.pi/(x*k))/(2*s.pi/(y*k)),y/x)

payload = dict(problem_id='cycle-inhibition-preserves-robust-isci2026118084', tool='SymPy', verified=True,
               source_sha256='d9a9d24ac04339844f4c0d4cfcebb0a5fdbaee82131abf73689b59e1ad84f446', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
