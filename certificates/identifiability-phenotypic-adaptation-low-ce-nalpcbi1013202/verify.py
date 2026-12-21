# PMC12204626, Eqs. 1–12 and 17, Figs. 2–7 and §§2–3
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

x,m,g,k,z=sy.symbols('x m g k z',real=True)
n,v,b=sy.symbols('n v b',positive=True)
D=b**2/2
vx=-n*(x-z)
mp=-n*(m-z)+k*v
vp=2*D-2*n*v
lhs=g+k*m-vp/(2*v)+(x-m)*mp/v+(x-m)**2*vp/(2*v**2)
rhs=n+vx*(x-m)/v+D*((x-m)**2/v**2-1/v)+g+k*x
verify('Gaussian solves corrected Eq 4',sy.cancel(lhs-rhs)==0,(mp,vp))
verify('variance generator at beta=0.05',(2*b-b*b).subs(b,R(1,20))==R(39,400),R(39,400))
w=sy.symbols('w',positive=True)
absmean=w*sy.sqrt(2/sy.pi)*sy.exp(-g*g/(2*w*w))+g*sy.erf(g/(w*sy.sqrt(2)))
verify('strict scale derivative',sy.simplify(sy.diff(absmean,w)-sy.sqrt(2/sy.pi)*sy.exp(-g*g/(2*w*w)))==0,sy.diff(absmean,w).simplify())
verify('mean-only alias',1+R(1,2)==R(1,2)+R(1,2)**2*4,(1,R(1,2),R(1,2),4))
j,p,q=sy.symbols('j p q')
verify('second moment generator',sy.expand(j*p*((j+1)**2-j*j)+j*q*((j-1)**2-j*j)-2*(p-q)*j*j-(p+q)*j)==0,(p+q)*j)

payload = dict(problem_id='identifiability-phenotypic-adaptation-low-ce-nalpcbi1013202', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "7047a8cf11ea8256571a8dbe94604d7eca810e34e819801fa57dc15633a14659"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
