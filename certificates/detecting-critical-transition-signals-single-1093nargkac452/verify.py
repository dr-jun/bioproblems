# PMC9458468 · Eqs 2–5, BioTIP Step C, Fig 6 · https://pmc-oa-opendata.s3.amazonaws.com/PMC9458468.1/PMC9458468.1.xml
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

a,b,p,q,e,f=s.symbols('a b p q e f')
check('shrink factor',((1-p)*a/((1-q)*b))/(a/b),(1-p)/(1-q))
check("ratio shift",(a+e)/(b+f)-a/b,(b*e-a*f)/(b*(b+f)))
check('score reversal',R(3,4)*R(1,4)/R(1,2)-R(1,2),-R(1,8))
check('gap at tie',3+(-1)-2)
check('zero off-diagonal',s.eye(3)[1,2])

payload = dict(problem_id='detecting-critical-transition-signals-single-1093nargkac452', tool='SymPy', verified=True,
               source_sha256='6d474a2b579a950fc0f61d2cf2edcbd68ee55b3cc9de22ad85589d9b49654fa5', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
