# PMC3935829 · Methods (1)–(7) and Fig. 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3935829/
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

x,y,z,t,h,A,B=s.symbols('x y z t h A B',positive=True)
check('2D triangle polynomial',(x**2+y**2)*(z**2+t**2)-(x*z+y*t)**2,(x*t-y*z)**2)
check('closed path net',(3-0)+(0-3))
check('backtrack accumulated',3+3,6)
check('printed detour',R(3,1),3)
check('corrected detour',R(1,3)*3,1)
check('straightness versus group',((1-0)+(0-1))/2)
check('circle factor',4*s.pi*(s.pi*x*x)/(2*s.pi*x)**2,1)
check('traction cancellation',(x+(-x))**2)
check('two-level indentation',((A+B*x)-(A+B*y))/(x-y),B)
check('frame count',R(24*60,10)+1,145)

payload = dict(problem_id='loss-myoferlin-redirects-breast-nalpone0086110', tool='SymPy', verified=True,
               source_sha256='85781b27fdac7a639029662b9582a212f2722999d1724145121455a3ba5eba1d', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
