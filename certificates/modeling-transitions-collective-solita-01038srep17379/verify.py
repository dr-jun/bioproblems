# PMC4667179 · Eq. 1 and input equation in Methods, Figs. 2–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4667179/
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

x,y,U,V,A,B,h,j,z,L,K=s.symbols('x y U V A B h j z L K',positive=True)
def row(q,T,u,d):
    return (T-q)*u-q*d
F=row(x,U,A,h);G=row(y,V,B,j)
check('expanded Rac balance',F,U*A-(A+h)*x)
check('at zero',F.subs(x,0),U*A)
check('at ceiling',F.subs(x,U),-U*h)
check('nullcline',F.subs(x,U*A/(A+h)))
check('input recovery',F.subs(A,h*x/(U-x)))
check('finite shift gain',U*(A+z)/(A+h+z)-U*A/(A+h),U*h*z/((A+h)*(A+h+z)))
check('silencing',G.subs(V,0),-(B+j)*y)
p,q,r,t,a,b=s.symbols('p q r t a b')
fx=F.subs({A:A+p*z,h:h+q*z,x:x+z},simultaneous=True)
fy=F.subs(A,A+r*z)
gx=G.subs(B,B+t*z)
gy=G.subs({V:V+b*z,j:j+a*z,y:y+z},simultaneous=True)
J=s.Matrix([[v.diff(z).subs(z,0) for v in pair] for pair in [(fx,fy),(gx,gy)]])
check('Rac diagonal',J[0,0],(U-x)*p-x*q-A-h)
check('Rho diagonal',J[1,1],b*B-y*a-B-j)
check('fold test',J.det(),J[0,0]*J[1,1]-(U-x)*(V-y)*r*t)
check('implicit nullcline slope product',J.det()/(J[0,0]*J[1,1]),1-J[0,1]*J[1,0]/(J[0,0]*J[1,1]))

payload = dict(problem_id='modeling-transitions-collective-solita-01038srep17379', tool='SymPy', verified=True,
               source_sha256='9c023de90900b07425056ca279834ea713ce4bfa9b0e757be02dab3fb8e25fac', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
