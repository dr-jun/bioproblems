# PMC5995845 · Methods, Eqs. 1–2, Fig. 2a · https://pmc.ncbi.nlm.nih.gov/articles/PMC5995845/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

n,v,Q,L,u,z=s.symbols('n v Q L u z',positive=True)
D=Q/v+n*s.log(v)
check('profile score',s.diff(D,v),(n*v-Q)/v**2)
check('interior optimum',D.subs(v,Q/n),n+n*s.log(Q/n))
check('curvature',s.diff(D,v,2).subs(v,Q/n),n**3/Q**2)
check('exact fit singularity',s.diff(D.subs(Q,0),v),n/v)
a,b,r,t,l,h=s.symbols('a b r t l h')
check('two minimizer comparisons',(b+l*t-a-l*r)+(a+h*r-b-h*t),(h-l)*(r-t))
check('log ratio',s.log(u*s.exp(z))-s.log(u),z)
check('downward change',s.exp(-s.log(3)),R(1,3))
check('orthogonal positive soft threshold',s.diff((z-u)**2+L*z,z).subs(z,u-L/2))
check('tie of distinct rates',((u+0-u)**2+L*u)-((0+u-u)**2+L*u))

payload = dict(problem_id='model-based-identification-tnf-s415400180058z', tool='SymPy', verified=True,
               source_sha256='3acc130d7af8c8d4917bbc0945908442787451bd7dbea5d519dc72b8bd5ae8cb', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
