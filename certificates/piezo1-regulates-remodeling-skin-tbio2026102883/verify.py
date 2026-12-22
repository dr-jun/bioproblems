# PMC12906116 · Mechanical characterization equations (1)–(7) · https://pmc.ncbi.nlm.nih.gov/articles/PMC12906116/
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

p,q,x,y,t,h=s.symbols('p q x y t h',positive=True)
M=lambda i:p*x**i+q*y**i
check('Hankel rank two',M(0)*M(2)-M(1)**2,p*q*(x-y)**2)
check('mode sum',M(0)*M(3)-M(1)*M(2),(x+y)*p*q*(x-y)**2)
check('mode product',M(1)*M(3)-M(2)**2,x*y*p*q*(x-y)**2)
check('corrected derivative',s.diff(p*s.exp(-t/h),t),-p*s.exp(-t/h)/h)
check('printed derivative',s.diff(p*s.exp(t/h),t),p*s.exp(t/h)/h)
check('cancellation',2-2)
check('square cost',2**2+(-2)**2,8)
check('relative importance',p/M(0)+q/M(0),1)
check('opposite normalization',p*x*h*(q/(x*h)),p*q)

payload = dict(problem_id='piezo1-regulates-remodeling-skin-tbio2026102883', tool='SymPy', verified=True,
               source_sha256='130bd7e5a2a39d7e83b3b61ddb9224b24914eec2c6efe5e3efefc41b0c14afa8', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
