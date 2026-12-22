# PMC13580764 · Eqs. (1)–(2), Table 1, Design Optimization to Inform Sampling Windows and Results · https://pmc.ncbi.nlm.nih.gov/articles/PMC13580764/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

a,b,c,d,x,y,t=s.symbols('a b c d x y t',positive=True)
M=s.Matrix([[a,c],[c,b]])
v=s.Matrix([x,y])
check('rank one gain',(M+v*v.T).det()-M.det(),b*x**2-2*c*x*y+a*y**2)
check('complete square',a*(b*x**2-2*c*x*y+a*y**2),(a*y-c*x)**2+(a*b-c**2)*x**2)
check('coordinate change',s.diag(x,y).det()**2*M.det(),(s.diag(x,y)*M*s.diag(x,y)).det())
check('volume increase',s.diag(4,R(1,2)).det(),2)
check('second variance worsens',s.diag(4,R(1,2)).inv()[1,1],2)
check('rank loss',s.Matrix([[1,2],[2,4]]).det())
check('three marginal intervals',1-3*R(1,10),R(7,10))
check('sharp disjoint failure sets',100-10-10-10,70)
check('within reported bounds',int(all(l<=a<=b<=h for l,h,a,b in [(1,14,2,4),(7,28,12,18),(14,60,32,47)])),1)
check('relative errors',((t*(1+d))-t)/t,d)

payload = dict(problem_id='optimizing-clinical-designs-car-01002psp470274', tool='SymPy', verified=True,
               source_sha256='852d042346be1445d31a55ea1b0393296126051e90b6b937f1a4503a778fe818', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
