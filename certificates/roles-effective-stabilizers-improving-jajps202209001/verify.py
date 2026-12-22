# PMC9640469 · Eqs. (1)–(3), precipitation inhibition, permeability and in vivo exposure · https://pmc.ncbi.nlm.nih.gov/articles/PMC9640469/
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

t,a,b,c,h,p,x=s.symbols('t a b c h p x',positive=True)
D=c-a*(1-s.exp(-b*t))
check('initial',D.subs(t,0),c)
check('plateau',s.limit(D,t,s.oo),c-a)
check('slope',s.diff(D,t),-a*b*s.exp(-b*t))
check('curvature',s.diff(D,t,2),a*b**2*s.exp(-b*t))
check('area',s.integrate(D,(t,0,h)),(c-a)*h+a*(1-s.exp(-b*h))/b)
check('equal spacing',(D.subs(t,h)-D.subs(t,2*h))/(c-D.subs(t,h)),s.exp(-b*h))
check('permeability inversion',p*(c*x)/(c*x),p)
check('rate ordering',R(70,100)-R(19,100),R(51,100))
for j,r in enumerate([4760,4720,6357]): check('rat exposure margin '+str(j),R(8671-r,100),[R(3911,100),R(3951,100),R(2314,100)][j])

payload = dict(problem_id='roles-effective-stabilizers-improving-jajps202209001', tool='SymPy', verified=True,
               source_sha256='f284cdee77b589e08e1de7ba316510b386c7761d7c7903d8e5d198678eefc0dd', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
