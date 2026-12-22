# PMC6827891 · Eqs 4–11, differential network and adaptation score · https://pmc-oa-opendata.s3.amazonaws.com/PMC6827891.1/PMC6827891.1.xml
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

q,x,y,z,d=s.symbols('q x y z d')
check("duplicated columns",q*x+(1-q)*x,x)
check("objective excess",2*(2-z)**2+4*z-6,2*(z-1)**2)
check('adjacency entropy',-2*R(1,2)*s.log(R(1,2),2),1)
check("rank denominator",3*s.summation(x,(x,1,d)),3*d*(d+1)/2)
check("adaptation",(9-3)*R(1,3)/((4-2)*R(1,2)),2)

payload = dict(problem_id='differential-regulatory-network-based-nalpcbi1007435', tool='SymPy', verified=True,
               source_sha256='e6f2c0f8c7c3912411e739cb1e4cbb811766850d74bf82aa136c00e74ee922de', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
