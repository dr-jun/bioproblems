# PMC8003236 · §§2.3–2.6, Eqs. (1)–(4), §3.3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8003236/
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

t=s.symbols('t',real=True)
pdf=s.exp(-t*t/2)/s.sqrt(2*s.pi)
check('upper reversed integral',s.integrate(pdf,(t,s.oo,0)),-R(1,2))
check('lower gaussian',s.integrate(pdf,(t,-s.oo,0)),R(1,2))
check('total',s.integrate(pdf,(t,-s.oo,s.oo)),1)
d,V,T,m,n=s.symbols('d V T m n',positive=True)
z=(d-T*V**(-n))/(m*T*V**(-n))
check('index',z,(d*V**n/T-1)/m)
check('dose derivative',s.diff(z,d),V**n/(m*T))
check('volume derivative',s.diff(z,V),d*n*V**(n-1)/(m*T))
check('alternative exponents',R(1,2)**2-R(1,2)**4,R(3,16))

payload = dict(problem_id='biophysical-acute-late-toxicity-ancers13061390', tool='SymPy', verified=True,
               source_sha256='b837abe45aa50e272cc4086bbc599f84cc0fe03898b8bd60c06f832b3b4ec114', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
