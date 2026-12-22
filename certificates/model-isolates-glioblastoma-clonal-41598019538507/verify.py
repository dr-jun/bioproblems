# PMC6874607 · Methods Eqs. (1) and (2), Supplemental Fig. 2 reference · https://pmc.ncbi.nlm.nih.gov/articles/PMC6874607/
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

t,u,n,z,b,w=s.symbols('t u n z b w',positive=True)
bad=lambda t:n*(b*t)**2
good=lambda t:n*2**(b*t)
check('origin failure',bad(0))
check('one doubling failure',bad(1/b),n)
check('corrected origin',good(0),n)
check('semigroup',s.expand_power_exp(good(t+u)),good(t)*good(u)/n)
check('six day calibration',good(144).subs(b,R(1,144)),2*n)
check('decline lost',bad(144).subs(b,-R(1,144)),n)
check('decline restored',good(144).subs(b,-R(1,144)),n/2)
M=w*s.exp(b*t)+(1-w)*s.exp(z*t)
check('mixture curvature',s.expand(M*M.diff(t,2)-M.diff(t)**2),w*(1-w)*(b-z)**2*s.exp(b*t)*s.exp(z*t))
check('static corrected',good(t).subs(b,0),n)

payload = dict(problem_id='model-isolates-glioblastoma-clonal-41598019538507', tool='SymPy', verified=True,
               source_sha256='3e3abea39c344c9bce367a5df4d8c44b7ca91d08c397af76b6d7867c525e62de', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
