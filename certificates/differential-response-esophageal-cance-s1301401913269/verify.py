# PMC6615091 · Clonogenic survival assays, Results on survival and double-strand break repair · https://pmc.ncbi.nlm.nih.gov/articles/PMC6615091/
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

t,c,p,q,k=s.symbols('t c p q k',positive=True)
check('control normalization',(t/p)/(c/q),t*q/(c*p))
check('scale invariance',(t*k/(p*k))/(c/q),t*q/(p*c))
x,y,z,a,b,d=s.symbols('x y z a b d')
check('weighting defect',3*(a*x+b*y+d*z)-(a+b+d)*(x+y+z),(a-b)*(x-y)+(a-d)*(x-z)+(b-d)*(y-z))
check('unweighted A',(1+R(1,4)+R(1,4))/3,R(1,2))
check('pooled A',(1+9+9)/73,R(19,73))
check('constant B',R(2,5)*73/73,R(2,5))
check('reversal',s.sign((R(1,2)-R(2,5))*(R(19,73)-R(2,5))),-1)

payload = dict(problem_id='differential-response-esophageal-cance-s1301401913269', tool='SymPy', verified=True,
               source_sha256='bd254a6dd8cd12280dc8bc3244e127725d6d34b16fd08857f0d11b2f3e42a1e7', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
