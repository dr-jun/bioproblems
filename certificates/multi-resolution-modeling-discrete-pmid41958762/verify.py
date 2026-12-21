# PMC13058938 · SPG process, Eqs. 3–8 and derivation after Eq. 11 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13058938/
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

m,v,p,q,z,a,b,u,w=s.symbols('m v p q z a b u w',positive=True)
check('Eq. 8 printed mean at (2,8)',R(4,8)*R(2,8),R(1,8))
check('corrected mean',m**2/v*v/m,m)
check('corrected variance',m**2/v*(v/m)**2,v)
G=(1+v/m*p*(1-z))**(-m**2/v)
check('mixed count mean',s.diff(G,z).subs(z,1),m*p)
check('mixed count variance',s.diff(G,z,2).subs(z,1)+m*p-(m*p)**2,m*p+v*p**2)
check('factorial cumulant obstruction',(a*u+b*w)*(a*u**3+b*w**3)-(a*u**2+b*w**2)**2,a*b*u*w*(u-w)**2)

payload = dict(problem_id='multi-resolution-modeling-discrete-pmid41958762', tool='SymPy', verified=True,
               source_sha256='845aaf7bd50b755bd488db9a6b951c92eb6b9097438ddd3fd043dc32319d149d', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
