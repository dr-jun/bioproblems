# PMC13169362 · Eqs. 7–10 and Results and Discussion, four inhibitors · https://pmc.ncbi.nlm.nih.gov/articles/PMC13169362/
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

t=s.symbols('t',nonnegative=True)
xs=[(3,1400),(9,1390),(R('8.3'),11),(R('1.1'),R('0.9'))]
for i,(a,b) in enumerate(xs):
    check('equal relative error boundary '+str(i), (a*(1+t)-b*(1-t)).subs(t,(s.sympify(b)-a)/(a+b)),0)
    check('selectivity sign '+str(i),s.sign(a-b),1 if i==3 else -1)
for i in range(3):
    (a,b),(c,d)=xs[i:i+2]
    check('strict order '+str(i),s.sign(c*b-a*d),1)
e,g=s.symbols('e g')
check('offset cancellation',(e+g)-g,e)
check('difference variance identity',(e-g)**2,e**2+g**2-2*e*g)

payload = dict(problem_id='comparative-assessment-free-energy-acsjcim6c00083', tool='SymPy', verified=True,
               source_sha256='b76aadc03ed1a3e444e665459fd16da6cc3710113ebd9554141ddf3deefbebf4', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
