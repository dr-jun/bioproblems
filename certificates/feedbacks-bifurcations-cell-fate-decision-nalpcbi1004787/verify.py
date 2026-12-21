# PMC4771203 · Fig. 3C, S1 Text Table C p. 7, S1 Code complete and modular apoptotic models · https://pmc.ncbi.nlm.nih.gov/articles/PMC4771203/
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

P,C,g,r,u,b,M,x,A,B=s.symbols('P C g r u b M x A B',positive=True)
flux=(u+b*C**2)*P
check('total balance',r-g*P-flux+flux-g*C,r-g*(P+C))
check('table total',30/(3*s.Integer(10)**-13),10**14)
check('code total',30/(3*s.Integer(10)**-4),10**5)
q=x/(1-x)-B*x**2
check('fold derivative',s.diff(q,x)*(1-x)**2,1-2*B*x*(1-x)**2)
check('sharp gain ceiling',4-27*x*(1-x)**2,(1-3*x)**2*(4-3*x))
check('code autocatalysis',10**(-s.Integer(12))*10**10/(3*s.Integer(10)**-4),R(100,3))
check('zero input roots',(A+B*x**2)*(1-x)-x, (1-x)*(A-q))

payload = dict(problem_id='feedbacks-bifurcations-cell-fate-decision-nalpcbi1004787', tool='SymPy', verified=True,
               source_sha256='04b85e8e5ccc6cdc5d1d7c9e2e53981673a7767ea6606ff8b39989a7f79b5519', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
