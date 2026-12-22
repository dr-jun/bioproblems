# PMC8616073 · Eqs. (5)–(8), §§2.1–2.2, Figs. 1 and 5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8616073/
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

A,x,y,d,K,r,p,k=s.symbols('A x y d K r p k',positive=True)
H=lambda z:z**2/(A*A+z*z)
check('detectability increment',H(x*r)-H(x),A**2*x**2*(r**2-1)/((A**2+r**2*x**2)*(A**2+x**2)))
check('gain ceiling',H(x*r)-H(x)-(r-1)/(r+1),-(r-1)*(A**2-r*x**2)**2/((r+1)*(A**2+r**2*x**2)*(A**2+x**2)))
check('perfusion and recognition',p*k*d*H(x*r)-k*d*H(x),k*d*((p-1)*H(x*r)+H(x*r)-H(x)))
check('max gain witness',(H(x*r)-H(x)).subs({A:2,x:1,r:4}),R(3,5))
check('learning projection',x*k*(d-y)*x+r*k*(d-y)*r,k*(d-y)*(x**2+r**2))
check('output target odds',d-(d*K/(1-d))/(K+d*K/(1-d)))

payload = dict(problem_id='theoretical-evaluation-impact-hyperthe-ancers13225764', tool='SymPy', verified=True,
               source_sha256='2f3b0a2648142e42fc7eb4a58e18bdbba4a949cc55e5a2a6d5506e862b881728', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
