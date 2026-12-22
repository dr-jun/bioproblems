# PMC8274935 · Eqs. (1)–(6), Fig. 6 and restitution discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC8274935/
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

A,D,p,q,t,u,g=s.symbols('A D p q tauA tauD g',positive=True)
x=((1-D)*q+D*(1-A)*p)/(1-A*D)
step=lambda y:q+D*(p+A*(y-p)-q)
check('cycle',step(x),x)
check('contraction',s.diff(step(g),g),A*D)
deriv=-s.diff(x,A)*A*g/t-s.diff(x,D)*D*(1-g)/u
l=(1-D)*A*D/t
r=(1-A)*D/u
check('sensitivity',deriv,(p-q)*(l*g-r*(1-g))/(1-A*D)**2)
check('zero slope',deriv.subs(g,0),-(p-q)*r/(1-A*D)**2)
check('critical',deriv.subs(g,r/(l+r)))
check('critical source',r/(l+r),1/(1+u/t*(1-D)*A/(1-A)))
check('APD zero',x.subs(A,1),q)
check('DI zero',x.subs(D,1),p)

payload = dict(problem_id='rate-dependent-effects-lidocaine-cardiac-210202342', tool='SymPy', verified=True,
               source_sha256='3e2a5ae11d96010862da20a03a7cd0869ea8cb65c382fb17e4d483225086abe7', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
