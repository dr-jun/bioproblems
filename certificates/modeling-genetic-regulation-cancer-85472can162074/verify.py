# PMC5380541 · Model equations (1)–(5), shifted Hill function and metabolic phenotypes · https://pmc.ncbi.nlm.nih.gov/articles/PMC5380541/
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

x,y,z,g,k,u,v,b=s.symbols('x y z g k u v b',positive=True)
F=(1+u*x)/(1+x)
check('difference',F-(1+u*y)/(1+y),(x-y)*(u-1)/((1+x)*(1+y)))
check('half',F.subs(x,1),(1+u)/2)
check('saturation',s.limit(F,x,s.oo),u)
check('inverse',F.subs(x,(b-1)/(u-b)),b)
check('rate zero',g*F-k*v*(g*F/(k*v)),0)
check('production and degradation ratio',F/((1+v*x)/(1+x)),(1+u*x)/(1+v*x))
check('coincidence',s.diff((1+u*x)/(1+v*x),x),(u-v)/(1+v*x)**2)

payload = dict(problem_id='modeling-genetic-regulation-cancer-85472can162074', tool='SymPy', verified=True,
               source_sha256='3e3496253bc03a5de138782494a92895fa048b65409ea028cff86b99b5415ed2', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
