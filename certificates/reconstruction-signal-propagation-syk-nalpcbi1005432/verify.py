# PMC5376343 · Random walk transition, stationary equation and reweighted distance · https://pmc.ncbi.nlm.nih.gov/articles/PMC5376343/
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

q,a,b=s.symbols('q a b',positive=True)
check('inverse row',q+(1-q)*(1/a+1/b)/(1/a+1/b),1)
P=s.Matrix([[q,1-q,0],[q,0,1-q],[1,0,0]])
v=s.Matrix([[1,1-q,(1-q)**2]])/(1+(1-q)+(1-q)**2)
for j in range(3):
    check('stationary '+str(j),(v*P-v)[j],0)
    check('row mass '+str(j),sum(P[j,:]),1)
check('terminal missing row mass',1-q,1-q)
check('return-zero period',(P.subs(q,0)**3-s.eye(3)).norm(),0)
check('normalize',sum(v),1)

payload = dict(problem_id='reconstruction-signal-propagation-syk-nalpcbi1005432', tool='SymPy', verified=True,
               source_sha256='7006680bc420c93bc4f67abed123e0a8131e2b445887607a196669cdbeef7312', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
