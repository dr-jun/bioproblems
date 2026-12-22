# PMC5697800 · §§3–5, Assumptions 1–2, Theorems 1–3, Corollaries 1–3, (1)–(5) and simulation density · https://pmc.ncbi.nlm.nih.gov/articles/PMC5697800/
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

t=s.symbols('t',positive=True)
def hazard(a):
    S=(s.exp(-a*t)+s.exp(-2*a*t))/2
    return -s.diff(S,t)/S
for a in [1,2]:
    check('at time zero '+str(a),hazard(a).subs(t,0),R(3*a,2))
    check('at log 2 '+str(a),hazard(a).subs(t,s.log(2)),[R(4,3),R(12,5)][a-1])
check('compressed ratio',(hazard(2)/hazard(1)).subs(t,s.log(2)),R(9,5))
p,u,v,x,y=s.symbols('p u v x y')
check('covariance condition',p*u*x+(1-p)*v*y-(p*u+(1-p)*v)*(p*x+(1-p)*y),p*(1-p)*(u-v)*(x-y))
check('printed simulation mass',s.integrate(s.exp(-3)*s.exp(-s.exp(-2)*t),(t,0,s.oo)),s.exp(-1))
check('restored simulation mass',s.integrate(s.exp(-3)*s.exp(-s.exp(-3)*t),(t,0,s.oo)),1)

payload = dict(problem_id='use-summary-comorbidity-measures-s1074201701712', tool='SymPy', verified=True,
               source_sha256='b6d2c9a7798a18341d6908f2c6153942b2d1ee9ffeae54f60791031fabcb84b8', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
