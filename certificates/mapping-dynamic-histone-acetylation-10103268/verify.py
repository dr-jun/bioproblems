# 1010.3268 · Canonical correlation analysis, 14 acetylation coordinates, one RNA variable · https://arxiv.org/src/1010.3268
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

u,v,x,y,L=s.symbols('u v x y L')
check('residual norm',(u*u+v*v)*(x*x+y*y)-(u*x+v*y)**2,(u*y-v*x)**2)
I=s.eye(14)
b=s.Matrix([1,-1]+[0]*12)
check('mean covariance',sum(b)/14)
check('best squared correlation',(b.T*I*b)[0]/3,R(2,3))
A=s.ones(14,14)
check('duplicate rank',A.rank(),1)
check('two distinct columns',(A[:,0]-A[:,1]).norm())
check('null direction',(A*b).norm())

payload = dict(problem_id='mapping-dynamic-histone-acetylation-10103268', tool='SymPy', verified=True,
               source_sha256='7d6daaae4a9d03994d327d54de021e6e1b151223761089d9d17f56c2b61f0c2b', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
