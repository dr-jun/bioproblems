# PMC10560657 · Eqs. 1–10 and 23–24, Identifiability, Tables 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10560657/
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

r,s3,w,h,x,a,b,q,p,k=s.symbols('r s w h x a b q p k',positive=True)
u=(1-a)*r*(1-q)
v=(1-b)*s3*(1-p)
D=s.Matrix([r*q*x,u*x,s3*p*u*x,v*u*x,w*(1-k)*v*u*x])
check('Q1',D[0]/(r*x),q)
check('alpha',1-D[1]/(r*(1-q)*x),a)
check('Q3',D[2]/(s3*D[1]),p)
check('beta',1-D[3]/(s3*(1-p)*D[1]),b)
check('Q4',1-D[4]/(w*D[3]),k)
check('jet determinant',D.jacobian([q,a,p,b,k]).det(),-r**2*(1-q)*x*x*s3**2*(1-p)*D[1]**2*w*D[3])
check('printed leak',b*(1-p)+v-s3*(1-p),b*(1-p)*(1-s3))
check('conserving repair',b*s3*(1-p)+v,s3*(1-p))
X,Y,z,f,g=s.symbols('X Y E f g')
check('common dilution',(X*(g-z*Y)-Y*(f*X-z*X))/X**2,g/X-f*Y/X)
for i,Q,P,A,B in [('5',R(83014,100000),R(9081,100000),R(88,10**10),R(32,10**13)),('6',R(82180,100000),R(8754,100000),R(17,10**13),R(7,10**10))]:
    d={r:10,s3:10,q:Q,p:P,a:1-A,b:1-B}
    check('immortal inflow coefficient '+i,(u*v).subs(d),100*(1-Q)*(1-P)*A*B)

payload = dict(problem_id='fitting-parameters-therapies-ode-tumor-00285023020009', tool='SymPy', verified=True,
               source_sha256='7c6041b7a022d6f29f7505c611c78386977f47cacba338e22b11dac73bbc6227', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
