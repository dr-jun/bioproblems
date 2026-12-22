# 2211.05591 · Fig 1 and Supplement Mean-field model, model_junction2–5, lpunto1 and l1eQf · https://arxiv.org/src/2211.05591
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

L,k,g,C,E,h,u,z,v,w,t=s.symbols('L k g C E h u z v w t',positive=True)
b=(C+E)/h
eq=L*(2*k-b)/(2*k+g-b)
check('steady length',(2*k+g-b)*eq,L*(2*k-b))
check('contraction',L-eq,L*g/(2*k+g-b))
check('second rest length',-E*(v-w),-E/h*h*(v-w))
check('printed slip witness',(-E*(v-w)+C*(v-w)).subs({C:1,E:2,v:2,w:1}),-1)
A=s.Matrix([[-(2*k+g)/(2*u),b/(2*u)],[h,-h]])
check('contraction generator',A.det(),h*(2*k+g-b)/(2*u))
check('mode discriminant',A.trace()**2-4*A.det(),((2*k+g)/(2*u)-h)**2+2*b*h/u)
check('left null vector at pole',(2*u*A[0,0]+b/h*A[1,0]).subs(E,h*(2*k+g)-C),0)
check('tension effect',C/h*z-E/h*z,(C-E)*z/h)

payload = dict(problem_id='tension-remodeling-controls-topologica-221105591', tool='SymPy', verified=True,
               source_sha256='3336ac693f9c700c7f73ff9f55b90feaa1aede48715bf5c0cd9ae68e80e496e1', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
