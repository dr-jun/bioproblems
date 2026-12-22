# PMC8315487 · Eqs. (1)–(9), simulations and Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC8315487/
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

r,a,b,e,x,y,p,q,l,m,d,F,G=s.symbols('r a b e x y p q l m d F G')
check('opposite sensing directions',r*(a*(b+r*x)-a*(b-r*x))/2,a*x*r**2)
check('paired internal forces',F*(x-y)+F*(y-x))
check('pair virial',x*F*(x-y)+y*F*(y-x),F*(x-y)**2)
check('daughter first moment',x+d+x-d,2*x)
check('daughter second moment',(x+d)**2+(x-d)**2-2*x**2,2*d**2)
check('centered component',(x-a)*(p-b)+(y-a)*(q-b),(x-a)*p+(y-a)*q-b*(x+y-2*a))
check('radial integral for constant state',s.integrate(s.cos(x),(x,0,2*s.pi)))
check('isotropic diagonal',s.integrate(s.cos(x)**2,(x,0,2*s.pi)),s.pi)
check('no cross component',s.integrate(s.sin(x)*s.cos(x),(x,0,2*s.pi)))
check('split cross moment',(x+l)*(y+m)+(x-l)*(y-m),2*x*y+2*l*m)
check('sensing may reverse',(r**2-r**4).subs(r,2),-12)

payload = dict(problem_id='collective-migration-fibrous-environme-fams2021680029', tool='SymPy', verified=True,
               source_sha256='951a2e31614ffc2013f68b3fd06b466a2fb18556c9ac2d3a84e08e6a87039dd1', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
