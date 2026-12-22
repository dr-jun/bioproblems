# 2412.16021 · energy-functional, target-stress-quadratic and spheroid kinematics · https://arxiv.org/src/2412.16021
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

l,R,H,W,a,b,c,x,y,z,d,e,f,g=s.symbols('l R H W a b c x y z d e f g')
def T(r,h,delta):return W+2*l*((R-H)*r-(R-H)**2/4-h+delta)
check('trace',sum(T(r,h,x+y+z) for r,h in zip((a,b,R-a-b),(x,y,z))),3*W+2*l*((R-H)*R-3*(R-H)**2/4+2*(x+y+z)))
check('anisotropy',T(a,x,g)-T(b,y,g),2*l*((R-H)*(a-b)-x+y))
check('constant curvature',T(R/3,0,0),W+l*(R-H)*(R+3*H)/6)
check('second isotropic branch',T(R/3,0,0).subs(R,-3*H),W)
check('trace degeneracy',T(R/3,0,0)-T(R/3,0,0).subs(R,c),l*(R-c)*(R+c+2*H)/6)
check('homothety derivative',s.diff(d**3*(W+l*(R/d**2-H)**2/2),d).subs(d,1),3*W-l*(R-H)*(R+3*H)/2)

payload = dict(problem_id='geometric-nature-homeostatic-stress-241216021', tool='SymPy', verified=True,
               source_sha256='f1247713af4084317ea55bf2912e761b62f9733a6005234451f80b209adf9171', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
