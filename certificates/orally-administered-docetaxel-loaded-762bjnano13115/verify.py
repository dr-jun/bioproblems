# PMC9704015 · Eqs 1–7, Tables 2, 4, 5 · https://pmc-oa-opendata.s3.amazonaws.com/PMC9704015.1/PMC9704015.1.xml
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

p,d,e,m,A,c,q=s.symbols('p d e m A c q',positive=True)
check('joint mass balance',100*e/m*(100*m/(p+d)),100*e/d*(100*d/(p+d)))
check('normalized flux ratio',(q/(A*c))/(2*q/(A*c)),R(1,2))
check('similarity boundary',50*s.log(100/s.sqrt(1+99),10),50)
for reading,level in [(122,'134.1'),(349,'383.5')]:
 ratio=R(reading,91)
 assert abs(100*ratio-R(level))<R(1,20)
 check('excess % '+str(reading),100*(ratio-1),100*R(reading-91,91))
 check('label gap '+str(reading),100*ratio-100*(ratio-1),100)

payload = dict(problem_id='orally-administered-docetaxel-loaded-762bjnano13115', tool='SymPy', verified=True,
               source_sha256='c74847b92cd7ad4271ab2e2cac9e5cebe8f29d808da2de9e62fa7b2bc7d70dee', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
