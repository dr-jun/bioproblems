# arXiv:2612.19888 · Systems 1 and nondim_3D, stability threshold RI_z, virtual cohort · https://arxiv.org/src/2612.19888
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

x,y,z=s.symbols('x y z')
b=1+z/(1+z)
a=2*b/3
m=b/3
g=(1+x**2/(1+x**2))/2
f=s.Matrix([x*(a*(1-x)-b*y),(m*y+1)*g-y,R(5,3)-x*z-y*z-z])
at={x:0,y:R(2,3),z:1}
for j,t in enumerate(f):check('steady '+str(j),t.subs(at))
check('immune threshold',(2*a*(1-m/2)/b).subs(at),1)
J=f.jacobian([x,y,z]).subs(at)
for j,t in enumerate(J*s.Matrix([1,-R(1,46),-R(27,46)])):check('center '+str(j),t)
check('stable trace',J.trace(),-R(29,12))
check('stable determinant',J[1:,1:].det(),R(23,18))
check('quadratic',s.limit(f[0].subs({y:R(2,3)-x/46,z:1-27*x/46})/x**2,x,0),-R(89,92))
check('tumor face',f[0].subs(x,0))

payload = dict(problem_id='priming-anti-tumor-immunity-nutritional-jmbs2026109863', tool='SymPy', verified=True,
               source_sha256='69e71a957118fd412696fc972308e9d1530f3a91a56629ba03f8756809daa1d5', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
