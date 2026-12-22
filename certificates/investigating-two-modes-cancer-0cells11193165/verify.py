# PMC9561977 · §2.3 and §§3.1–3.3, Figs. 2–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9561977/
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

n=s.symbols('n',nonnegative=True)
d=R(204,1000)+R(21,1000)*n/(37500+n)
check('threshold right',d.subs(n,60000),R(204,1000)+R(21,1625))
check('daily upper gap',R(225,1000)-d,R(1575,2)/(37500+n))
check('growth of loss rate',s.diff(d,n),R(1575,2)/(37500+n)**2)
check('large count limit',s.limit(d,n,s.oo),R(225,1000))
for k in [0,25,50,75,98,100]:
 lo=max(k+5-100,0)
 hi=min(k,5)
 coeff=[s.binomial(k,j)*s.binomial(100-k,5-j) for j in range(6)]
 check('range lower '+str(k),min(j for j,x in enumerate(coeff) if x),lo)
 check('range upper '+str(k),max(j for j,x in enumerate(coeff) if x),hi)
 check('mass '+str(k),sum(coeff),s.binomial(100,5))

payload = dict(problem_id='investigating-two-modes-cancer-0cells11193165', tool='SymPy', verified=True,
               source_sha256='69e81775b17de7a672e2d914ab22b04139f9e9cfcaa8454d3f6241e99c3b3d7e', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
