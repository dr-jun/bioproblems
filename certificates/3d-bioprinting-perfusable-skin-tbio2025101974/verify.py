# PMC12212249 · Eqs. (4)–(7), barrier measurements and permeability · https://pmc.ncbi.nlm.nih.gov/articles/PMC12212249/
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

a,b,t,d,i,j,h,u,w,x,y=s.symbols('a b t d i j h u w x y',positive=True)
P=lambda i,j,b:d*(j-i)/(4*t*(i-b))
check('affine optics',P(u*i+w,u*j+w,u*b+w),P(i,j,b))
check('inverse',P(i,i+4*t*(i-b)*x/d,b),x)
check('baseline drift',P(i,j,b+h)-P(i,j,b),P(i,j,b)*h/(i-b-h))
check('same TEER',a*((i+w)-(j+w)),a*(i-j))
check('printability',s.pi/(4*(4*s.pi*a/u**2)),u**2/(16*a))
check('surface volume',2*s.pi*(d/2)*a/(s.pi*(d/2)**2*a),4/d)
c=lambda z:x-y*z*(2*h-z)/(2*u)
check('diffusive balance',u*s.diff(c(t),t,2),y)
check('far no flux',s.diff(c(t),t).subs(t,h))
check('minimum',c(t)-c(h),y*(t-h)**2/(2*u))
check('same optical slope different minimum',c(h).subs({x:1,h:1,u:1,y:1})-c(h).subs({x:1,h:1,u:1,y:R(3,2)}),R(1,4))

payload = dict(problem_id='3d-bioprinting-perfusable-skin-tbio2025101974', tool='SymPy', verified=True,
               source_sha256='9a708d6701b3ac29fc3598323d542f12e4e828cc6c22c0f975fffcc72baebf06', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
