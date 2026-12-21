# arXiv:1808.01954 · Vertex model Eq. vm, Fig. 1G and Fig. 4, catch bond model and model implementation · https://arxiv.org/abs/1808.01954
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

p,g,a,k,t,f,x,y,u,v=s.symbols('P gamma Gamma k t f x y u v',positive=True)
raw=a*p**2+g*p
square=a*(p+g/(2*a))**2
check('offset',square-raw,g**2/(4*a))
check('forces',s.diff(square-raw,p))
check('restoring stiffness',raw.diff(p,2),2*a)
w=s.exp(-k*t)
check('exponential survival',w.diff(t),-k*w)
check('two modes',w*(1-w),R(1,4)-(w-R(1,2))**2)
check('equal fractions',w.subs(k,s.log(2)/t),R(1,2))
h=25*s.exp(-f/R(3125,1000))+R(6,1000)*s.exp(-f/R(6944,10000))
check('zero load',h.subs(f,0),R(25006,1000))
check('force derivative',h.diff(f),-8*s.exp(-8*f/25)-R(15,1736)*s.exp(-R(625,434)*f))
check('power identity',a*v**2-u*v+u**2/(4*a),(2*a*v-u)**2/(4*a))

payload = dict(problem_id='cooperation-dual-modes-cell-motility-180801954', tool='SymPy', verified=True,
               source_sha256='8c40d37523af116df27655e1afbe800a3aecdcad9c06444bf389893c18cff35f', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
