# PMC11186957 · Eqs. (1)–(9), (14)–(45), speed and distance control · https://pmc.ncbi.nlm.nih.gov/articles/PMC11186957/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

t,a,g,b,c,T,z=s.symbols('t a g b c T z',positive=True)
# backward time z=T-t
V=(1-s.exp(-g*z))/g
Y=a*(s.exp(-g*z)-s.exp(-b*z))/(b-g)
check('distance adjoint',s.diff(V,z)+g*V,1)
check('printed distance residual',s.diff(-V,z)-g*V-1,-2)
check('terminal velocity adjoint',s.diff(s.exp(-g*z)-1,z)+g*s.exp(-g*z))
check('printed terminal residual',s.diff(s.exp(-a*z)-1,z)+g*s.exp(-a*z),(g-a)*s.exp(-a*z))
check('transducer',s.diff(Y,z)+b*Y,a*s.exp(-g*z))
check('repeated pole',s.limit(Y,b,g),a*z*s.exp(-g*z))
check('distance transducer',s.diff((a*(1-s.exp(-b*z))/b-Y)/g,z)+b*(a*(1-s.exp(-b*z))/b-Y)/g,a*V)
check('plateau',-g*c+a*(g*c/a))
check('plateau inhibitor',s.diff(z*g*c/a,z),g*c/a)
check('unscaled stimulus example',R(1,4)+R(1,4),R(1,2))

payload = dict(problem_id='optimal-control-collective-electrotaxis-epit-11538024013198', tool='SymPy', verified=True,
               source_sha256='18695454facd781978a8cfa75b1db18f89f0309bdc4729e290a3b2eb4ba5530a', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
