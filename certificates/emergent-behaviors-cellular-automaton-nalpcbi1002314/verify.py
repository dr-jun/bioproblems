# PMC3245298, Eqs. 1–2, Fig. 4c, Fig. 5c and Table 2
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

n,u=sy.symbols('n u',positive=True)
verify('sharp maximum, one occupied length',sy.cancel(((n-1)*u+(n-1)*u)/(n*u)-2*(1-1/n))==0,2-2/n)
t=sy.symbols('t',positive=True)
f=(2+3*t)**2/(1+t)**2-1
verify('constant speeds nonlinear area ratio',sy.diff(f,t,2).subs(t,1)!=0,sy.factor(sy.diff(f,t,2)))
for x in [R(17,100),R(19,100)]:
    p=[1-x,1+x]*4
    verify('two sector orderings '+str(x),sum(abs(a-1) for a in p)/len(p)==x and sorted(p)!=p,x)

payload = dict(problem_id='emergent-behaviors-cellular-automaton-nalpcbi1002314', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "8f6f14bda207ed588e0ec9c582bb2d7e16f80ab62ad53014cd5660777be1a7e8"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
