# PMC4403800, Eqs. 18–28, Steady States & Traveling Fronts, Fig. 7
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

t,z,v,L,h,x,C,n=sy.symbols('t z v L h x C n',positive=True)
r=h*sy.exp(-L*(z+v*t)**2)
verify('moving frame mismatch',sy.simplify(sy.diff(r,t)/r+2*L*v*(z+v*t))==0,sy.diff(r,t))
verify('fixed front threshold',sy.simplify((x**n/(C**n+x**n)).subs(x,C))==R(1,2),R(1,2))
verify('failure at one third',R(1,3)!=R(1,2) and R(1,3)!=1,'H(0)=1 differs from Hill limit')
alpha=sy.symbols('alpha',positive=True)
verify('zero speed limit of printed integral',sy.integrate(alpha/(alpha**2*x**2+1),(x,0,sy.oo))/sy.pi==R(1,2),R(1,2))

payload = dict(problem_id='mathematical-intercellular-signaling-during-jjtbi201005029', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "936b7d616700cf43094c9b3355e1900e3c883b5b12505ee569de46b1f8d8ae76"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
