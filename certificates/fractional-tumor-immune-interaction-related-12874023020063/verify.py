# PMC10440950 · Eqs. 2.1–3.5, 3.15–3.21, Theorems 3.5–3.9, Corollary 3.10, Eq. 4.4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10440950/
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

t,b,c=s.symbols('t b c',real=True)
P=t**2-t+R(1,6)
check('orthogonal to constant',s.integrate(P,(t,0,1)))
check('orthogonal to linear',s.integrate(P*t,(t,0,1)))
check('irreducible error',s.integrate(P**2,(t,0,1)),R(1,180))
check('distance functional',s.integrate((t**2-b-c*t)**2,(t,0,1)),R(1,180)+(b+R(1,6)+(c-1)/2)**2+(c-1)**2/12)
for n in range(1,7):
 check('collapse '+str(n),1+sum((-1)**j*s.binomial(n,j)/s.factorial(j)*t for j in range(1,n+1)),1+(s.laguerre(n,1)-1)*t)
check('Caputo integral',s.integrate(t**(-R(1,2)),(t,0,1)),2)

payload = dict(problem_id='fractional-tumor-immune-interaction-related-12874023020063', tool='SymPy', verified=True,
               source_sha256='4ebbb5ee7c1ef10ceadde7af47dcbb7e4421363286d17b209f607ac2cec758d2', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
