# PMC13574337 · Results, Fig. 4C, equations (1)–(7), force–velocity interpretation · https://pmc.ncbi.nlm.nih.gov/articles/PMC13574337/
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

v,c,b,f,g,d,k,m,L,x=s.symbols('v c b f g d k m L x')
A=c*(b*v+f*v**2+g*v**3)
h=s.diff(A,v)-d
check('vertex',h,c*(b-f**2/(3*g))-d+3*g*c*(v+f/(3*g))**2)
J=s.Matrix([[0,1],[-k/m,h/m]])
check('contrast polynomial',(L*s.eye(2)-J).det(),L**2-h*L/m+k/m)
check('elastic tangent through zero',s.diff(-k*x-g*x**2,x).subs(x,0),-k)
check('negative slope damping',J.trace().subs({b:-2,c:1,d:1,m:1,v:0}),-3)
check('power',m*v*(h*v-k*x)/m+k*x*v,h*v*v)
w=s.symbols('w',positive=True)
check('logistic slope bound gap',R(1,4)-w/(1+w)**2,(1-w)**2/(4*(1+w)**2))

payload = dict(problem_id='sarcomere-dynamic-instability-stochast-7554elife97321', tool='SymPy', verified=True,
               source_sha256='45415c84dd50eedea7c0311d77e93e535635fff9cc2980101867ae884c98d9f3', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
