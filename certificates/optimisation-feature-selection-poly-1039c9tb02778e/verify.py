# PMC7412864 · Drug uptake and diffusion measurements, equations (1)–(4) in ugt1, ugt2, ugt4, ugt6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC7412864/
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

k,l,a,b,h,u,v=s.symbols('k l a b h u v',positive=True)
y=k*(a-l)
z=k*(b-l)
check('flux from two times',(z-y)/(b-a),k)
check('lag from two times',(a*z-b*y)/(z-y),l)
check('coefficient',h**2*(z-y)/(6*(a*z-b*y)),h**2/(6*l))
check('thickness elasticity',s.diff(h**2/(6*l),h)*h/(h**2/(6*l)),2)
check('lag elasticity',s.diff(h**2/(6*l),l)*l/(h**2/(6*l)),-1)
check('GAG inversion',v*(1+((u-v)/v)*100/100),u)
check('single point alias',2*(3-2)-1*(3-1))

payload = dict(problem_id='optimisation-feature-selection-poly-1039c9tb02778e', tool='SymPy', verified=True,
               source_sha256='b3ac687f42cac4cb44dae457775d749f97735523c6ef1a892307c518568a8804', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
