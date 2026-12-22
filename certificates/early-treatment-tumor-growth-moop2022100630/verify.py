# PMC9808481 · Methods (TGR, TG, inclusive CT dates), Tables 1–2, Figs. 1–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9808481/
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

r,h,x,y=s.symbols('r h x y',positive=True)
check('monthly',s.exp(3*s.log(r)),r**3)
check('cutoff',1+R(104,1000),R(138,125))
check('inverse',s.simplify(3*s.log(s.exp(h*s.log(R(138,125))/3))/h),s.log(R(138,125)))
check('diameter derivative',s.diff(3*s.log(y/x)/h,y),3/(h*y))
check('training sum',43+30,73)
check('calendar nonadditivity',R(2*100,3044)-R(100,3044),R(25,761))
check('two months',100*(s.sqrt(R(138,125)**2)-1),R(52,5))

payload = dict(problem_id='early-treatment-tumor-growth-moop2022100630', tool='SymPy', verified=True,
               source_sha256='227ce2c251e3916184a3ba2aedcaa2f187ecb5abbfb6b5c8ee99679470f5de25', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
