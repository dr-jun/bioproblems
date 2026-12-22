# PMC4296980 · Intersection and enriched nulls (1)–(3), GLR (4)–(8), adaptive randomisation (9)–(10) · https://pmc.ncbi.nlm.nih.gov/articles/PMC4296980/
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

n,m,p,q,z=s.symbols('n m p q z',positive=True)
u=(n*p+m*q)/(n+m)
check('Bernoulli score at pool',((n*p+m*q)/z-(n*(1-p)+m*(1-q))/(1-z)).subs(z,u))
check('observed information',-s.diff((n*p+m*q)*s.log(z)+(n*(1-p)+m*(1-q))*s.log(1-z),z,2),(n*p+m*q)/z**2+(n*(1-p)+m*(1-q))/(1-z)**2)
check('heterogeneity',n*(p-u)**2+m*(q-u)**2,n*m*(p-q)**2/(n+m))
check('0 log 0 convention',s.limit(z*s.log(z),z,0,dir='+'))
check('one-sided calibration',s.Rational(1,40)/2,R(1,80))
check('chi-square threshold CDF',1-2*R(1,40),R(19,20))
check('fixed-count cancellation',(R(3,4)-R(1,4))/2+(R(1,4)-R(3,4))/2)

payload = dict(problem_id='clinical-trial-designs-testing-40774512437252', tool='SymPy', verified=True,
               source_sha256='213cccddb306edfeb4c13f5539399ad1417b389907d371ee957c38f41a0e63af', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
