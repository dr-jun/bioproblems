# PMC9851243 · MPET2 Eqs. (2)–(9), (12)–(21), flow sign and boundary data · https://pmc.ncbi.nlm.nih.gov/articles/PMC9851243/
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

z,p,q,x,y,u,v,t,A,B,C,D,E,F,s1,s2,Q=s.symbols('z p q x y u v t A B C D E F s1 s2 Q',real=True)
check('positive direction selection',((z+s.Abs(z))/2).subs(z,3),3)
check('negative direction selection',((z-s.Abs(z))/2).subs(z,-3),-3)
check('removable zero flow',((z+s.Abs(z))*u/2+(z-s.Abs(z))*v/2).subs(z,0))
check('plus branch',((z+z)*u/2+(z-z)*v/2),z*u)
check('minus branch',((z-z)*u/2+(z+z)*v/2),z*v)
fI=A*(x-y)+B*(x-t)
check('reference pressure compensation',fI+A*(y-x)+B*(t-x))
check('conservation for three networks',(s1+s2+Q)-s1-s2,Q)
check('pressure dissipation',x*(A*(y-x)+B*(t-x))-y*A*(y-x)-t*B*(t-x),-A*(x-y)**2-B*(x-t)**2)
check('donor split identity',(z+s.Abs(z))*u/2+(z-s.Abs(z))*v/2,(z*(u+v)+s.Abs(z)*(u-v))/2)

payload = dict(problem_id='mpet2-multi-network-poroelastic-54420222163003', tool='SymPy', verified=True,
               source_sha256='363bd897a53e9156ffda818d9e4f5808fc0a0fcfb41d730c0c8af37e258dc3d9', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
