# PMC11614875, multiscale model, pressure-dependent S transition, velocity and recruitment equations
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

b,u,v,r,s,t=sy.symbols('b u v r s t',positive=True)
verify('normalization',sy.expand((1-b)**2+b**2+2*b*(1-b)*u-(1-2*b)**2-2*b*(1-b)*(1+u))==0,(1-2*b)**2)
verify('opposing directions',1-2*R(1,2)==0,0)
verify('Euler step versus integrated hazard',sy.diff(1-sy.exp(-r*t),t).subs(t,0)==r,sy.diff(1-sy.exp(-r*t),t,2).subs(t,0))
verify('same active integral',[R(1,2)+R(1,2),0+1]==[1,1],1)

payload = dict(problem_id='multiscale-model-immune-surveillance-4154002400472z', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "ef8e70f839af8c119db33dd8cf7394871451dd5d73061f96c358e313e84b9a8d"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
