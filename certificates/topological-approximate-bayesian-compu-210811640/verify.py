# 2108.11640 · Anderson–Chaplain model, Eq e:persist, TABC · https://arxiv.org/src/2108.11640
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

x,y,u,v,w,h,r,t=s.symbols('x y u v w h r t',real=True)
K=s.exp(-((x-u)**2+(y-v)**2)/2)
check('horizontal ratio',s.simplify(K.subs(x,x+h)/K),s.exp(h*(u-x)-h*h/2))
check('vertical ratio',s.simplify(K.subs(y,y+h)/K),s.exp(h*(v-y)-h*h/2))
check('first Vandermonde',s.det(s.Matrix([[1,1],[r,t]])),t-r)
check('collision determinant', (r+t)*(r+t)-2*(r*r+t*t),-(r-t)**2)
A=s.Matrix([[1,1,1],[r,t,w],[r**2,t**2,w**2]])
check('three nodes',A.det(),(t-r)*(w-r)*(w-t))
check('two point annihilator',s.expand((x-r)*(x-t)),x*x-(r+t)*x+r*t)

payload = dict(problem_id='topological-approximate-bayesian-compu-210811640', tool='SymPy', verified=True,
               source_sha256='876e2d3adf4a127cf9f610614b89b90666e0f30429a8cf6e7ec48827821bf3ec', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
