# 2603.04170 · adhesion force, edge length rate and adhesion vertex force · https://arxiv.org/src/2603.04170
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

a,k,D,p,l,x,y,u,v=s.symbols('a k D p l x y u v',positive=True)
q=p*a**3*k/(a**2*k+8*D)
check('on-rate sensitivity',s.diff(q,k),8*p*a**3*D/(a**2*k+8*D)**2)
check('diffusion sensitivity',s.diff(q,D),-8*p*a**3*k/(a**2*k+8*D)**2)
check('saturation',s.limit(q,k,s.oo),p*a)
check('zero rate at positive diffusion',s.limit(q,k,0))
n=s.Matrix([x,y]); w=s.Matrix([u,v])
M=q*l*n*n.T
check('rank defect',M.det())
check('power',-w.dot(M*w),-q*l*(x*u+y*v)**2)
check('transverse kernel',(M*s.Matrix([-y,x])).norm()**2)

payload = dict(problem_id='adhesion-double-edged-sword-260304170', tool='SymPy', verified=True,
               source_sha256='fc7f65d537985051057cc8184f311c1ca58099c0c301f51ac6483333d784cd35', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
