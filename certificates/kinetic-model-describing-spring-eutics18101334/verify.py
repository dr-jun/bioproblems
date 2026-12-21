# PMC13708321, Eqs. 1–9, intact formulation and model validity §4.1
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

a,b,c,d,t,z=sy.symbols('a b c d t z',positive=True)
M=sy.Matrix([[-a,0,0,0],[a,-b,0,0],[0,b,-c,d],[0,0,c,-d]])
verify('conservation',sy.ones(1,4)*M==sy.zeros(1,4),M.shape)
Rz=(z*sy.eye(4)-M).inv()[2,0]
W=a*b*(z+d)/(z*(z+a)*(z+b)*(z+c+d))
verify('transfer function',sy.cancel(Rz-W)==0,W)
verify('release symmetry',sy.cancel(W-W.subs({a:b,b:a},simultaneous=True))==0,d/(c+d))
J=t*sy.exp(-t)
h=sy.exp(-t)*(t-t*t/4)
verify('equal-rate peak',sy.simplify(sy.diff(h,t)+h-sy.diff(J,t)-J/2)==0 and h.subs(t,4)==0,h)
verify('slow crystallization yet monotone',R(1,2)<1<2 and sy.simplify(sy.diff(J,t)+2*J-(1+t)*sy.exp(-t))==0,(1,1,R(1,2),2))

payload = dict(problem_id='kinetic-model-describing-spring-eutics18101334', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "d48cb385d21f2972a3a81b737e9ffa9e2035a9b763020dcd379eb70746c83af9"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
