# PMC10042520 · Mass transport model, Eqs. 1–2, Fig. 1E–F · https://pmc.ncbi.nlm.nih.gov/articles/PMC10042520/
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

import mpmath as mp
t,z,s0,u=s.symbols('t z s0 u',positive=True)
K=lambda n,x:s.besselk(n,x)
def original(t,z):
    return 2*z**2*(z*K(1,t)-K(1,t/z))/(z*t*K(0,t)*(1-z**2))
def printed(t,z):
    return 2*s0*(K(1,t)-z*K(1,t*z))/(t*(z**2-1)*K(0,t*z))
check('printed rescaling',printed(t,z),s0*original(t*z,z))
check('restored form',printed(t/z,z),s0*original(t,z))
H=t*K(1,t)
dH=s.diff(H,t).subs(K(2,t),K(0,t)+2*K(1,t)/t)
check('Bessel primitive',dH,-t*K(0,t))
q=H/K(0,t)
check('strict ratio derivative',s.diff(q,t).subs(K(2,t),K(0,t)+2*K(1,t)/t),t*((K(1,t)/K(0,t))**2-1))
check('mass of scaled weight',s.integrate(2*z**2*u/(1-z**2),(u,1,1/z)),1)
mp.mp.dps=35
def F(t,z):
    return 2*z**2*(z*mp.besselk(1,t)-mp.besselk(1,t/z))/(z*t*mp.besselk(0,t)*(1-z*z))
for n,d,l,k in [(1,10,1,2),(1,1,1,2),(1,10,9,10),(3,1,1,5)]:
    a=mp.mpf(n)/d;b=mp.mpf(l)/k
    true=F(a,b);shifted=F(a*b,b)
    assert 0<true<shifted<1
    checks.append(dict(name=f'ratio {n}/{d}, sqrt fraction {l}/{k}',ok=True,
                       eq1=mp.nstr(true,15),eq2=mp.nstr(shifted,15)))

payload = dict(problem_id='mass-transport-model-radiation-jrobp202204044', tool='SymPy', verified=True,
               source_sha256='2a8a4858262b28bc9777de95afa2f644e2e797ffa735ef3e23abd41d2e9298e2', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
