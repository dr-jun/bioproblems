# PMC3540180 · Design equations [1]–[3], covariate sets, results and limitations · https://pmc.ncbi.nlm.nih.gov/articles/PMC3540180/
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

a,b,h,k,y,w,p=s.symbols('a b h k y w p')
q=p*a+(1-p)*b
check('hidden binary imbalance',(p*a*h+(1-p)*b*k)/q-(p*(1-a)*h+(1-p)*(1-b)*k)/(1-q),p*(1-p)*(a-b)*(h-k)/(q*(1-q)))
check('precision loss',p/a+(1-p)/b-1/q,p*(1-p)*(a-b)**2/(a*b*q))
check('no instrument effect',(p/a+(1-p)/b-1/q).subs(a,b))
check('two point weights',(1/R(4)+R(3,4))/2,R(1,2))
check('balanced excess',(1/R(1,4)+1/R(3,4))/2-2,R(2,3))
check('unmeasured contrast',R(3,4)*2+R(1,4)-R(1,4)*2-R(3,4),R(1,2))
check('opposite endpoint',R(3,4)+R(1,4)*2-R(1,4)-R(3,4)*2,-R(1,2))

payload = dict(problem_id='variable-selection-propensity-score-i101002pds3356', tool='SymPy', verified=True,
               source_sha256='e92de6fa91353e096b123507244354ec497cfe88d16e30d4eba2c454071db664', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
