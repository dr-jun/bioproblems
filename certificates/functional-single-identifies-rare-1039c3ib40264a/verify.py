# PMC4369918 · Methods, predicted cluster viability, relative coordinates and motility · https://pmc.ncbi.nlm.nih.gov/articles/PMC4369918/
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

p,w,u,v=s.symbols('p w u v')
A=1-(1-p)**2; B=1-(1-p)**3
check('difference between sampling units',(2*u*A+3*v*B)/(2*u+3*v)-(u*A+v*B)/(u+v),u*v*(B-A)/((2*u+3*v)*(u+v)))
check('independent pairs',A.subs(p,R(1,2)),R(3,4))
check('random cluster',((A+B)/2).subs(p,R(1,2)),R(13,16))
check('random clustered cell',((2*A+3*B)/5).subs(p,R(1,2)),R(33,40))
check('positive association gap',A-p,p*(1-p))
check('upper gap',2*p-A,p**2)
check('continuous sensitivity',s.diff(B,p),3*(1-p)**2)

payload = dict(problem_id='functional-single-identifies-rare-1039c3ib40264a', tool='SymPy', verified=True,
               source_sha256='aebf650184483cd3d2ab6aa484347fe618093e62b58cd27d596048b40412ce70', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
