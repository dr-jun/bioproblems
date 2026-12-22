# PMC5723521 · Target conformity, normal tissue sparing and ranking (1)–(7) · https://pmc.ncbi.nlm.nih.gov/articles/PMC5723521/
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

k,x,y,t,h=s.symbols('k x y t h',positive=True)
check('cool penalty at threshold',s.exp(-k*x).subs(x,0),1)
check('hot penalty slope',s.diff(s.exp(-k*x**2),x).subs(x,0))
check('cold slope',s.diff(s.exp(-k*x),x).subs(x,0),-k)
check('multiplicative penalty',s.exp(-x)*s.exp(-y),s.exp(-x-y))
check('label inversion A',R(4,5)*R(9,10),R(18,25))
check('label inversion B',R(9,10)*R(4,5),R(18,25))
check('partition threshold',R(3,50)*2-R(1,10),R(1,50))
check('strictly finite penalty',s.exp(-s.log(2)),R(1,2))

payload = dict(problem_id='dose-volume-based-tool-0jacmpv5i41981', tool='SymPy', verified=True,
               source_sha256='5f166078fceee238d6cb1d3eeb9e82422c55a41a10ca72134e1004bf46841ad2', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
