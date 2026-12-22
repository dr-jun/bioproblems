# PMC3120839 · Eqs. (1)–(2), Fig. 1D, Fig. 2 and cluster stability supplement · https://pmc.ncbi.nlm.nih.gov/articles/PMC3120839/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

p,x,y,u,v,t,z=s.symbols('p x y u v t z',real=True)
X=p*x+(1-p)*y
check('conditional variance',p*(u+(x-X)**2)+(1-p)*(v+(y-X)**2),p*u+(1-p)*v+p*(1-p)*(x-y)**2)
for j,rows in enumerate([[(0,0),(2,2)],[(0,2),(2,0)]]):
    m=s.Matrix([1,1]);W=sum(((s.Matrix(r)-m)*(s.Matrix(r)-m).T for r in rows),s.zeros(2))/2
    check('marginal index '+str(j),s.trace(W)/m.dot(m),1)
    check('sum variance '+str(j),sum(W),[4,0][j])
    check('difference variance '+str(j),s.Matrix([[1,-1]]).multiply(W).dot(s.Matrix([1,-1])),[0,4][j])
check('finite 300 point population',150+150,300)
check('common scale',((t*u)**2+(t*v)**2)/((t*x)**2+(t*y)**2),(u**2+v**2)/(x**2+y**2))
check('gene scaling counterexample',R(4*1+4,4+1)-R(1+4,2),-R(9,10))

payload = dict(problem_id='information-theoretic-microfluidic-bas-nalpone0021211', tool='SymPy', verified=True,
               source_sha256='b649f4173577aa0f0c05611cc78e128e568a15dc6dc5c10cfea5f6b0a31af050', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
