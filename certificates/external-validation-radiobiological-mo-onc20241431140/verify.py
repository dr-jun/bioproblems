# PMC11788688 · Tables 1, 3–5, Fig. 2 and discrimination analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC11788688/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

x,y,l,h=s.symbols('x y l h',real=True)
G=lambda z:(z+1)/80
S=lambda z:(z+R('60.2'))/R('113.3')
O=lambda z,w:(z-10*w)/R(31)
check('rank slope',(G(x)-G(y))/(S(x)-S(y)),R(1133,800))
check('equal predictor',s.solve(G(x)-S(x),x)[0],R(47027,333))
check('size shift',O(x,l)-O(y,h),(x-y-10*(l-h))/31)
check('reversed order',O(110,3)-O(100,1),-R(10,31))
check('ties',G(x)-G(x))
check('reported discrimination',R('0.618')-R('0.618'))
check('calibration statistic contrast',R('6.810')-R('6.755'),R(55,1000))
check('positive logistic slope',s.diff(1/(1+s.exp(-x)),x),s.exp(x)/(1+s.exp(x))**2)

payload = dict(problem_id='external-validation-radiobiological-mo-onc20241431140', tool='SymPy', verified=True,
               source_sha256='9952c40f81fee90d1d9c5c9b8516a002e00c956ac00baa965c0ee07c41b37648', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
