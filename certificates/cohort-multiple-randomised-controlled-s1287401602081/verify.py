# PMC5000409 · Table 1, Analysis methods, Simulation procedure, Discussion of 2SPS/2SRI · https://pmc.ncbi.nlm.nih.gov/articles/PMC5000409/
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

p,q,r,t,y,x,b,w,a,z=s.symbols('p q r t y x b w a z',positive=True)
check('individual and clinician combined refusal',1-(1-p)*(1-q),p+q-p*q)
check('Weibull log scale to hazard',s.diff((t/(a*s.exp(-b/z)))**z,t),z*t**(z-1)*s.exp(b)/a**z)
mix=(1-r)*s.exp(-y*t)+r*s.exp(-x*t)
hr=-mix.diff(t)/mix
check('baseline mix',hr.subs(t,0),(1-r)*y+r*x)
check('hazard variation',s.together(hr.diff(t)*mix**2),-r*(1-r)*(x-y)**2*s.exp(-x*t)*s.exp(-y*t))
check('2SPS divisor example',R(3,4)/R(1,4),3)
check('recovered signal',R(3,4)/(1-R(1,4)),1)
check('no refusal',mix.subs(r,0),s.exp(-y*t))
check('no uptake',mix.subs(r,1),s.exp(-x*t))
check('variance restoration',(1-r)**2*(w/(1-r)**2),w)

payload = dict(problem_id='cohort-multiple-randomised-controlled-s1287401602081', tool='SymPy', verified=True,
               source_sha256='d99c5f7078882ed47ce2c2ed8bade1c9d3ec180f14a367c5c2b37173ecf501dd', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
