# PMC6600169 · Eqs 1–3, Tables 10–11 and logistic regression methods · https://pmc-oa-opendata.s3.amazonaws.com/PMC6600169.1/PMC6600169.1.xml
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

b,c,t,z=s.symbols('b c t z',real=True)
check('cumulant',s.diff(z+b*t+c*t*t,t,2),2*c)
check('time unit cancellation',2*(c*60**2)/(60*b)**2,2*c/b**2)
for i,(a,q,r,d) in enumerate(((12,1,0,8),(4,0,1,2),(5,0,0,2),(12,0,0,9),(4,0,0,3))):
 check('hits '+str(i),R(a+d,a+q+r+d),[R(20,21),R(6,7),1,1,1][i])
check('validation lower-end failure count',7-4-3)
check('100 ml scaled fractional growth',R('19.30')/R('18.08')-1,R(61,904))
check('1000 ml ratio of means',R('18.69')/R('17.93')-1,R(76,1793))
check('risk priority tie',1*3*5-5*3*1)

payload = dict(problem_id='quality-design-approach-multiple-ecules24112066', tool='SymPy', verified=True,
               source_sha256='34340b2dad683dd656f9cdadb420f114c19033e27e9400e3e5126c404c6e75b0', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
