# PMC8271219 · Population dynamics model formulation and Fig. 5A–F · https://pmc.ncbi.nlm.nih.gov/articles/PMC8271219/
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

x,c,d,r,p,q=s.symbols('x c d r p q',positive=True)
f=s.exp(x)/(s.exp(x)+c)
check('method expression increases',s.diff(f,x),c*s.exp(x)/(s.exp(x)+c)**2)
check('decreasing death',s.diff(1-f,x),-c*s.exp(x)/(s.exp(x)+c)**2)
check('baseline union',d+(1-d)*(1-f),1-(1-d)*f)
for j in [R(1,2),1,2]:
    check('positive exponential '+str(j),j/(j+R(3,5))+R(3,5)/(j+R(3,5)),1)
G=r*(1-q)+(1-r)*p
check('fixed fraction',s.cancel((G-r).subs(r,p/(p+q))))
check('survival improvement',s.expand(G*x+(1-G)*c-r*x-(1-r)*c),(p*(1-r)-q*r)*(x-c))

payload = dict(problem_id='mechanistic-model-captures-emergence-3narcanzcab027', tool='SymPy', verified=True,
               source_sha256='fc4c82dbda49d5d362ad9156e74465e75482e0bb7f13da5c4a2f8d0b803023c4', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
