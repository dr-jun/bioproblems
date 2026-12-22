# PMC6146018 · Results, imaging analysis and asymmetry cutoff · https://pmc.ncbi.nlm.nih.gov/articles/PMC6146018/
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

a,b,q=s.symbols('a b q',positive=True)
r=(a-b)/(a+b)
check('swap',r.xreplace({a:b,b:a}),-r)
check('larger fraction',(1+r)/2,a/(a+b))
check('common offset',r.xreplace({a:a+q,b:b+q}),r*(a+b)/(a+b+2*q))
check('ratio inversion',(1+r)/(1-r),a/b)
check('cutoff cross product',5*(a+b)*(r-R(1,5)),4*a-6*b)
check('reverse example',r.subs({a:1,b:2}),-R(1,3))
check('boundary example',r.subs({a:3,b:2}),R(1,5))

payload = dict(problem_id='metabolic-control-cell-fate-bifurcations-01111imcb12040', tool='SymPy', verified=True,
               source_sha256='d7dc71a107c0460102d9384694ee2474d7eec053b65e823cde94f1463797d822', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
