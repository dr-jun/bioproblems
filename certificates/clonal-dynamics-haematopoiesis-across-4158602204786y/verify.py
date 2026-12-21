# PMC9177428, Supplementary Information pp. 14–15, rsimpop birth–death rates and logistic law
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

a,s,t,x,y,z,b,c=sy.symbols('a s t x y z b c',positive=True)
w=[x,y*sy.exp(a*s*t),z*sy.exp(a*b*t)]
p=[u/sum(w) for u in w]
avg=a*(s*p[1]+b*p[2])
for j,r in enumerate([0,a*s,a*b]):
    verify('competitive fraction '+str(j),sy.cancel(sy.diff(p[j],t)-p[j]*(r-avg))==0,p[j])
verify('day to year',sy.simplify(sy.exp(a*s)**365-sy.exp(365*a*s))==0,sy.exp(365*a*s)-1)
u=x/(x+y*sy.exp(a*s*t))
verify('logistic maximum speed',sy.factor(sy.diff(u,t)+a*s*u*(1-u))==0,a*s/4)
verify('common growth shift',sy.simplify((y*sy.exp((a*s+c)*t))/(x*sy.exp(c*t))-w[1]/x)==0,'invariant')

payload = dict(problem_id='clonal-dynamics-haematopoiesis-across-4158602204786y', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "1d8f4a14fec35104ddea6b8a0b2c193a8851e7d7d5cb778937573909a072a1d8"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
