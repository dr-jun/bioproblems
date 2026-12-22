# arXiv:1112.0465 · Single cell analysis, master equation, Fig. 4E–F, growth model and Fig. 5 · https://arxiv.org/abs/1112.0465
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

a,h,t,x,r,u,v=s.symbols('a h t x r u v',positive=True)
G=lambda z:r*z**4/(z**4+h**4)
check('monotone dose',s.diff(G(a),a),4*r*a**3*h**4/(a**4+h**4)**2)
check('half',G(h),r/2)
check('below threshold',G(h/2),r/17)
for j in range(3):
    check(f'weak moment {j}',2*(a/2)**j-a**j,(R(2,2**j)-1)*a**j)
check('printed linear density mass',s.integrate(a*(2*s.exp(-2*a)-s.exp(-a)),(a,0,s.oo)),-R(1,2))
check('correct density mass',s.integrate(a*(4*s.exp(-2*a)-s.exp(-a)),(a,0,s.oo)))
check('area conservation per bin',2*(a/2)*u-a*u)
check('mean time at next size',1/G(a/2)-1/G(a),15*h**4/(r*a**4))
check('dyadic inverse',2*v-(2*v-u),u)

payload = dict(problem_id='collective-single-cell-behavior-epithelial-11120465', tool='SymPy', verified=True,
               source_sha256='76f4a573d2fb588703a6a41aa9a91ed84a3d0c1cec3358d35f74688595323011', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
