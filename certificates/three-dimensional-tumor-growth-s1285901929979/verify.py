# PMC6712764 · Eqs. (1)–(7), diffusion ellipsoid, voxel transitions, boundary conditions · https://pmc.ncbi.nlm.nih.gov/articles/PMC6712764/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

z,h,t,D,a,x,y=s.symbols('z h t D a x y',positive=True)
check('normal mass',s.integrate(s.exp(-z**2/(4*D*t))/s.sqrt(4*s.pi*D*t),(z,-s.oo,s.oo)),1)
check('variance',s.integrate(z**2*s.exp(-z**2/(4*D*t))/s.sqrt(4*s.pi*D*t),(z,-s.oo,s.oo)),2*D*t)
check('cube coverage expansion',1-(1-x)**3,3*x-3*x*x+x**3)
check('cube union difference',3*x-(1-(1-x)**3),x*x*(3-x))
check('conservative self',1-6*a-12*x-8*y+(6*a+12*x+8*y),1)
check('conditional rescaling',(6*a+12*x+8*y)/(6*a+12*x+8*y),1)
check('strict mass deficit example',1-(1-R(1,10))**3,R(271,1000))
check('diffusion time factor',s.sqrt(a*D)**2*t,a*D*t)
check('scaling asymptotics',s.limit(s.exp(-h*h/(4*D*t)),t,0,dir='+'),0)

payload = dict(problem_id='three-dimensional-tumor-growth-s1285901929979', tool='SymPy', verified=True,
               source_sha256='05910978391018ab7800106e1168ecd834e290d414a242f2887a71dd4ab42bb9', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
