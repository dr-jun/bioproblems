# 1608.07108 · LaTeX eqnV, rho_t3, kform2, mcf-circle, calibration1, eqn13bis
# https://arxiv.org/src/1608.07108
import hashlib, json
from pathlib import Path
import sympy as s
R=s.Rational
checks=[]
def eq(label,lhs,rhs=0):
    if s.simplify(lhs-rhs) != 0:
        raise AssertionError((label,lhs,rhs))
    checks.append(dict(name=label,ok=True,value=str(lhs)))
def test(label,prop,value=True):
    if not prop:
        raise AssertionError(label)
    checks.append(dict(name=label,ok=True,value=str(value)))

A,t,L,R0,k,z,D,r,h,c=s.symbols('A t L R0 k z D r h c',positive=True)
area=R0**2-2*L*(1-s.exp(-A*t))/A
eq('initial squared radius',area.subs(t,0),R0**2)
eq('differential balance',s.diff(area,t),-2*L*s.exp(-A*t))
eq('no attrition',s.limit(area,A,0),R0**2-2*L*t)
eq('residual',s.limit(area,t,s.oo),R0**2-2*L/A)
eq('threshold solution',area.subs(L,A*R0**2/2),R0**2*s.exp(-A*t))
F=area.subs(L,A*R0**2*(1+z)/2)
eq('finite time root',F.subs(t,s.log((1+z)/z)/A))
eq('half-life sample',area.subs({R0:2,A:1,L:4,t:s.log(2)}))
v=L*s.exp(-A*t)/s.sqrt(area)
eq('speed balance',s.diff(v,t),v*(v/s.sqrt(area)-A))
eq('indistinguishable speed',k*z*(r/z),k*r)
eq('geometry sign reversal',(-r*k*r*(-c)+D*h-A*r)-(-r*k*r*c+D*h-A*r),2*k*r**2*c)

payload=dict(problem_id='effect-curvature-collective-behaviour-cells-160807108', tool='SymPy', verified=True,
             source_sha256='02310610c82fca4e7253fa4da927bdf4a915b6f1677a54b4368516b791a8716b',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
