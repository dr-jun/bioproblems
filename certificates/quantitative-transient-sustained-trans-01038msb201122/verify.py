# PMC3130555, Hill coefficient calculation Eqs. 1–3 and Fig. 4
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

u,n,b=sy.symbols('u n b',positive=True)
for p in [R(1,10),R(9,10)]:
    z=p/(1-p)
    verify('exact fractional level '+str(p),sy.cancel(z/(1+z)-p)==0,z)
verify('10-90 width',sy.expand_log(sy.log(9**(2/n)),force=True).simplify()==sy.expand_log(sy.log(81)/n,force=True).simplify(),sy.log(81)/n)
y=u**n/(b**n+u**n)
verify('log-dose elasticity',sy.simplify(u*sy.diff(y,u)-n*y*(1-y))==0,n/4)
verify('limit at threshold',y.subs(u,b)==R(1,2),R(1,2))

payload = dict(problem_id='quantitative-transient-sustained-trans-01038msb201122', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "06a13fbb7dc10a054f11b6068bf539c51fa55f528cd6ce44634fbee8f4a57f4c"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
