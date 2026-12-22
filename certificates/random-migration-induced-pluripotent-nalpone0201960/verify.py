# PMC6130871 · Methods, MSD and speed Eqs. (1)–(4), Fig. 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6130871/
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

v,b,t,a=s.symbols('v b t a',positive=True)
f=a*v*s.exp(-b*v**2)
check('normalization',s.integrate(f,(v,0,s.oo)),a/(2*b))
check('mean square',s.integrate(v**2*f.subs(a,2*b),(v,0,s.oo)),1/b)
for n in [2,3,7]:
    check('persistence '+str(n),n+2*sum(n-i for i in range(1,n)),n**2)
    check('alternation '+str(n),n+2*sum((n-i)*(-1)**i for i in range(1,n)),n%2)
check('unit conversion',R(15,60)**2/b/(4*R(15,60)),1/(16*b))

payload = dict(problem_id='random-migration-induced-pluripotent-nalpone0201960', tool='SymPy', verified=True,
               source_sha256='335d39976e1f685b27671436a4d2d15ecaa8b54fa5c4f85be9933df8f4d140bf', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
