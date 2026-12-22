# PMC2905228 · PK and PD analysis, Table 3, Discussion on 24 h PAGN · https://pmc-oa-opendata.s3.amazonaws.com/PMC2905228.1/PMC2905228.1.xml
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

t,a,b,h,x,y,z=s.symbols('t a b h x y z',positive=True)
check('mean exposure',s.integrate(x+(y-x)*t/h,(t,0,h))/h,(x+y)/2)
check('sampling duration',((x+y)*a/2+(y+z)*b/2)/(a+b)-(x+2*y+z)/4,(a-b)*(x-z)/(4*(a+b)))
check('two-bin recovery',a*x+b*y-(a+b)*(x+y)/2,(a-b)*(x-y)/2)
check('conditional fraction',R(7,9)*100,R(700,9))
for j in range(12):
 check('cross product '+str(j),7*(11-j)-2*j,77-9*j)
check('apparent clearance',x/(y*h)*h,x/y)

payload = dict(problem_id='phase-comparison-ammonia-scavenging-agent-ymgme201003014', tool='SymPy', verified=True,
               source_sha256='f370ccaf3799f8b912835e1a7fad0aaafa64bc98418ee24334e05acccf67d821', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
