# arXiv:1809.05936 · Problem J, V_R, weak formulation and Theorems on existence and differentiability · https://arxiv.org/src/1809.05936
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

u,v,h,k,r,l,b=s.symbols('u v h k r l b')
check('objective remainder',(r+l+k)**2-r**2-2*r*l,2*r*k+(l+k)**2)
check('voltage remainder',b*((u+h-v)**2-(u-v)**2-2*(u-v)*h),b*h**2)
A=s.Matrix([[1,1],[0,1]])
x=s.Matrix([1,0])
y=s.Matrix([0,1])
check('primal transverse',(y.T*A*x)[0])
check('transposed transverse',(y.T*A.T*x)[0],1)
check('ellipticity',(s.Matrix([[u,v]])*A*s.Matrix([u,v]))[0],(u*u+v*v+(u+v)**2)/2)
check('boundary mismatch left',-1-(-R(3,2)),R(1,2))
check('boundary mismatch right',1-R(3,2),-R(1,2))
check('adjoint left',-R(1,3)-R(2,3),-1)
check('adjoint right',R(1,3)+R(2,3),1)
check('incremental inverse',1/(u+h)-1/u+h/u**2,h**2/(u**2*(u+h)))

payload = dict(problem_id='cancer-detection-through-electrical-impedanc-3934mbe2021246', tool='SymPy', verified=True,
               source_sha256='3d2919736be5cb9cd6da0b50613fe36cda0d57f25b155f2d974daa4a480b38f7', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
