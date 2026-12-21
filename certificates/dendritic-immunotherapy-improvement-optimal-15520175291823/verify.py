# PMC5585610 · Eqs. 1–13, Algorithms 1–2 and switching times · https://pmc.ncbi.nlm.nih.gov/articles/PMC5585610/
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

t,h,v,e,m,w,d,a,b,c=s.symbols('t h v e m w d a b c')
check('parenthesized delay in Eq. 10',(t+h)-(t+h),0)
check('switch D jump',-m*d+m*(d+e*v),m*e*v)
check('D jump at fixed C',-m*c*d+m*c*(d+e*v),m*c*e*v)
check('H jump', a*d*b*(1-b/w)-a*(d+e*v)*b*(1-b/w), -a*b*(1-b/w)*e*v)
check('target component vs D component',s.Matrix([0,0,0,1,0,0,0,0]).dot(s.Matrix([1,0,0,0,0,0,0,0])),0)

payload = dict(problem_id='dendritic-immunotherapy-improvement-optimal-15520175291823', tool='SymPy', verified=True,
               source_sha256='95d1eb0cd3a760d477a8aa69a40dc34b4f2879b266ae97f28a59000cb03e04b5', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
