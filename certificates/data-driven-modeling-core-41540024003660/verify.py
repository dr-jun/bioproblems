# PMC11003984 · Network selection Eq. 1, regulatory kinetics Eqs. 2–3, perturbation score Eq. 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11003984/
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

x,z,t,n,N,p=s.symbols('x z t n N p',positive=True)
H=(1+t**2*z)/(1+z)
q=(1+z)*(1+t**2*z)
check('log slope',n*z*s.diff(H,z)/H,n*z*(t**2-1)/q)
check('sharp bound',q-z*(1+t)**2,(1-t*z)**2)
check('attainment',(n*z*s.diff(H,z)/H).subs(z,1/t),n*(t-1)/(t+1))
check('cutoff limit',s.limit(N+(x-N)*p,x,N),N)

payload = dict(problem_id='data-driven-modeling-core-41540024003660', tool='SymPy', verified=True,
               source_sha256='66e523364b2d786189c11279a68e189cfb6c24986f0c38d67bc8badd3bcc3e9b', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
