# PMC4694822 · Fig. 2 and stemness window, Supplementary Materials model formulation Eqs. 1–6 and OCT4 activation · https://pmc.ncbi.nlm.nih.gov/articles/PMC4694822/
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

x,h,y=s.symbols('x h y',positive=True)
f=x**2/(h**2+x**2)
check('inversion',f.subs(x,h*s.sqrt(y/(1-y))),y)
check('slope',s.diff(f,x),2*x*h**2/(h**2+x**2)**2)
for a in [R(1,4),R(13,20)]:
    check('window '+str(a),s.factor((f-a)*(x*x+h*h)),(1-a)*x*x-a*h*h)
for v,sign in [(277,-1),(278,1),(654,1),(655,-1)]:
    t=f.subs({h:480,x:v})
    check('integer margin '+str(v),s.sign((t-R(1,4))*(R(13,20)-t)),sign)
for v,sign in [(277128,-1),(277129,1),(654129,1),(654130,-1)]:
    t=f.subs({h:480000,x:v})
    check('single molecule margin '+str(v),s.sign((t-R(1,4))*(R(13,20)-t)),sign)

payload = dict(problem_id='coupling-modules-emt-stemness-oncotarget4629', tool='SymPy', verified=True,
               source_sha256='dd3b8610f335ea54a9f6773b0abfa32a5416a26654a019d3e129be59775d0a35', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
