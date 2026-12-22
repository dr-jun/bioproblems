# PMC6545815 · Eqs. (1)–(12), resting and migrating populations, viscoelastic response · https://pmc.ncbi.nlm.nih.gov/articles/PMC6545815/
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

a,b,c,d,t,z=s.symbols('a b c d t z',positive=True)
A=s.Matrix([[-a,b,0],[a,-b-c,d],[0,c,-d]])
S=a+b+c+d
P=b*d+a*c+a*d
check('mass conservation',sum((s.ones(1,3)*A)[i]**2 for i in range(3)))
check('decay characteristic polynomial',(z*s.eye(3)+A).det(),z*(z*z-S*z+P))
check('discriminant',S*S-4*P,(a+b-c-d)**2+4*b*c)
ones={a:1,b:1,c:1,d:1}
check('printed test fails at equal rates',(P*P-4*S).subs(ones),-7)
check('correct test succeeds',(S*S-4*P).subs(ones),4)
p=s.Matrix([b*d,a*d,a*c])/P
check('equilibrium sum',sum(p),1)
check('stationarity',sum(y*y for y in A*p))
check('printed resting minus corrected',1-a*(a+c)/P-p[0],a*(d-a)/P)
check('wrong total at unequal rates',(1-a*(a+c)/P+p[1]+p[2]).subs({a:2,b:1,c:1,d:1}),R(3,5))
check('parallel to serial ratio',p[2]/p[1],c/d)
L=(z*s.eye(3)-A).inv()*s.Matrix([1,0,0])
for i,n in enumerate([z*z+(b+c+d)*z+b*d,a*(z+d),a*c]):
    check('transform state '+str(i),L[i],n/(z*(z*z+S*z+P)))

payload = dict(problem_id='functional-epithelium-remodeling-respo-15520194892709', tool='SymPy', verified=True,
               source_sha256='d920d3b5d36a57a27322ae22fbc97da2a252edadbf9ef84115bce89c43b790c6', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
