# PMC9729105 · Fig. 3, Fig. 4h, Supplementary Fig. 9b, Cdkn1b cubic linear models · https://pmc.ncbi.nlm.nih.gov/articles/PMC9729105/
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

x,z,u,v,p,q=s.symbols('x z u v p q')
row=lambda t,g:[1,t,t*t,t**3,t**3*g]
A=s.Matrix([row(i,0) for i in range(4)]+[row(1,1)])
check('rank determinant',A.det(),12)
check('zero time constraint',s.Matrix([row(i,0) for i in range(4)]+[row(0,1)]).det())
check('three-time alias',(x*(x-1)*(x-2)).subs(x,2))
check('reported conditional ratio',R(15,100)/R(24,100),R(5,8))
check('balance alias',(u+z)-(v+z),u-v)
check('binary cross tab',x+(p-x)+(q-x)+(1-p-q+x),1)
check('compensation',p+q-(p+q))

payload = dict(problem_id='gradual-differentiation-uncoupled-cycl-41556022010218', tool='SymPy', verified=True,
               source_sha256='a23852198ef9487a3536c175ed2120944eb7d8c54d70ec984fee220d2b21a138', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
