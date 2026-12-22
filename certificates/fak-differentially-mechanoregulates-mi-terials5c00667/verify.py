# PMC12445294 · Wound area analysis at 0, 12, 24, 36, 48 h and migration results · https://pmc.ncbi.nlm.nih.gov/articles/PMC12445294/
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

a,b,c=s.symbols('a b c',positive=True)
check('identity',100*(1-b/a)+100*b/a,100)
check('initial closure',100*(1-a/a),0)
check('complete closure',100*(1-0/a),100)
check('two intervals',100*(1-c/a),100*(1-b/a)+100*b/a*(1-c/b))
check('equal baseline fractions',100*(1-c*b/(c*a)),100*(1-b/a))
check('expansion',100*(1-R(6,5)),-20)
check('five-time complement',sum(100*(1-R(i,4))+R(100*i,4) for i in range(5)),500)

payload = dict(problem_id='fak-differentially-mechanoregulates-mi-terials5c00667', tool='SymPy', verified=True,
               source_sha256='f7de5be7fac68cbd6dc59d6372b9ef52f36b67d648272e9f3cf5cf98423f781c', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
