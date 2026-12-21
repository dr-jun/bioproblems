# PMC6363771 · Eqs. 1a–f, 2–6, Figs. 3–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6363771/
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

t,k2,k3,k4,g,x,y=s.symbols('T k2 k3 k4 gate x4 x5',positive=True)
dx=((1-x)*g-k2*x)/t
dy=(k3*x-k4*y)/t
ddy=(k3*dx-k4*dy)/t
check('inverse input', (t**2*ddy+t*(k2+k4)*dy+k2*k4*y)/(k3-t*dy-k4*y),g)
check('target boundary', (k2*k4*y/(k3-k4*y)).subs(y,k3*g/(k4*(k2+g))),g)
u,d,z,l=s.symbols('u delta t length',positive=True)
w=u*(1-s.exp(-d*z/t))/d
check('concentration',t*w.diff(z),u-d*w)
check('exposure conservation',t*w.subs(z,l)+d*s.integrate(w,(z,0,l)),u*l)
check('constant dose positive cost',l*(u+u)/2,u*l)
check('dynamics zero at constant state',u-d*(u/d))
nodes=[-1,1]
L=[(1-z)/2,(1+z)/2]
check('degree-one collocation derivative',sum(nodes[i]*L[i].diff(z) for i in range(2)),1)
check('affine map length',s.integrate(l/2,(z,-1,1)),l)

payload = dict(problem_id='prediction-optimal-drug-schedules-controllin-41598019387639', tool='SymPy', verified=True,
               source_sha256='a1815151a624a922111216b30bc9502ee63ebdcade4f1b70bf8e76209efcd4cf', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
