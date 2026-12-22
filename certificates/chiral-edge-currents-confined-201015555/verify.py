# 2010.15555 · Eq active_stress and Fig 2b–c, tilt relation · https://arxiv.org/src/2010.15555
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

a,t,x,y,u,v=s.symbols('a t x y u v',real=True)
Q=s.Matrix([[x,y],[y,-x]])
J=s.Matrix([[0,1],[-1,0]])
S=a*Q-2*t*J*Q
R0=s.Matrix([[u,-v],[v,u]])
rot=R0*Q*R0.T
for i in range(2):
 for j in range(2):
  check('rotation %d%d'%(i,j),rot[i,j],S[i,j].subs({a:u*u-v*v,t:u*v}))
check('norm factor',-S.det(),(a*a+4*t*t)*(x*x+y*y))
check('extensile sign',S[0,0].subs({a:-1,t:0,x:1}),-1)
check('zero shear angle witness',rot[0,0].subs({u:1,v:0,x:1}),1)
check('half angle identity',(u*u-v*v)**2+4*u*u*v*v,(u*u+v*v)**2)

payload = dict(problem_id='chiral-edge-currents-confined-201015555', tool='SymPy', verified=True,
               source_sha256='b3cf906a5062168ea107286b05595de53d83ae7d49f36cbe815401c93e4b0422', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
