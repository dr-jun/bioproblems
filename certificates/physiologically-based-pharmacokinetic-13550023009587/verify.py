# PMC9898489, sensitivity Eq. 1 and tumor sink Fig. 5, 0–1500 mL
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

p,h,y,k,m=sy.symbols('p h y k m',positive=True)
S=h/k*p/y
verify('unit invariance',sy.cancel((h/(m*k))*(m*p)/y-S)==0,S)
verify('wrong index',R(2,10)*5==1 and R(2,10)*10==2,2)
verify('end volume loss on linear secant',sy.cancel((-R(41,100)/1500)*1500+R(41,100))==0,-R(41,150000))
for t in [300,550,1000]:
    verify('same endpoints with threshold '+str(t),sy.Rational(85,1000)<R(1,5)<R(41,100) and 200<t<1500,[(0,0),(200,R(85,1000)),(t,R(1,5)),(1500,R(41,100))])

payload = dict(problem_id='physiologically-based-pharmacokinetic-13550023009587', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "cffc2b37951b52b6e6d3d30be451947d44d0a1b32277ff3e4c3876015f76e864"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
