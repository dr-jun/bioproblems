# PMC10025957 · Fig. 5, nonlinear model, lrm formula and validation cohort · https://pmc.ncbi.nlm.nih.gov/articles/PMC10025957/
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

x=s.symbols('x',real=True)
F=x**3-2*(x-R(1,4))**3+(x-R(1,2))**3
check('linear right tail',F,3*x/8-R(3,32))
check('second derivative vanishes',F.diff(x,2))
for j in range(3):check('smooth at inner knot '+str(j),s.diff(-2*(x-R(1,4))**3,x,j).subs(x,R(1,4)))
check('third derivative jump',s.diff(-2*(x-R(1,4))**3,x,3),-12)
check('text model columns',s.Integer(6+2+4*4),24)
check('formula model columns',s.Integer(6+2*2+3*4),22)
check('shared knots can still disagree',s.expand(F).subs(x,1),R(9,32))

payload = dict(problem_id='generalized-non-linear-model-isci2023106330', tool='SymPy', verified=True,
               source_sha256='20f06f53b59b2d0470f623b2e56d163d71def7ac9031f625579e913c794ae77e', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
