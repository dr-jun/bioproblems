# PMC11999871 · Fig. 2b, Extended Data Fig. 4, large lumen energy ΔF, Equb · https://pmc.ncbi.nlm.nih.gov/articles/PMC11999871/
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

t,c,d=s.symbols('t c d')
E=(1-d*t)**2*(c+t**2)
q=t-2*d*t**2-d*c
check('energy derivative',s.diff(E,t),2*(1-d*t)*q)
check('double root',8*d*q,1-8*d**2*c-(4*d*t-1)**2)
for w,r in [(0,-R(17,50)),(R(3,4),R(11,400)),(1,-R(1,50))]:
 check('gradient '+str(w),q.subs({d:R(17,50),c:1,t:w}),r)

payload = dict(problem_id='mechanochemical-bistability-intestinal-organoi-240319900', tool='SymPy', verified=True,
               source_sha256='3dc8183316a7b6bea20dd21c3f127ebc7558c317880e25586ef9fefdf90deb93', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
