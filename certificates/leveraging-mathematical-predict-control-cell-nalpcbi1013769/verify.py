# PMC13132453 · Eqs. (1)–(3), model reduction and Eqs. (6)–(7) · https://pmc.ncbi.nlm.nih.gov/articles/PMC13132453/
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

a,b,f,r,k,l,u,v=s.symbols("a b f r k l u v",positive=True)
K=2*a*f/(r+a)*(k/l)**2
check('common rescaling invariance',K.subs({k:u*k,l:u*l}),K)
check('second rescaling invariance',K.subs({r:v*r,a:v*a}),K)
check('compensation',K.subs({k:u*k,f:f/u**2}),K)
for x,y in [(k,2),(l,-2),(f,1),(r,-r/(r+a)),(a,r/(r+a))]:
    check('log elasticity '+str(x),s.diff(K,x)*x/K,y)
check('aliased directions',K.diff(k)*k+K.diff(l)*l)
check('joint rescaling direction',K.diff(r)*r+K.diff(a)*a)

payload = dict(problem_id='leveraging-mathematical-predict-control-cell-nalpcbi1013769', tool='SymPy', verified=True,
               source_sha256='705716b09424f2bac04172e168dc274315f5a7c9726607a04939643e721afba1', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
