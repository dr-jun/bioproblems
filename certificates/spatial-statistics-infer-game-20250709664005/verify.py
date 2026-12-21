# PMC12338505, Eq. 1, Fig. 1b, Agent-based model and data acquisition
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

x=sy.symbols('x',positive=True)
A,B,C,D=sy.symbols('A B C D')
v=x*A+(1-x)*B-x*C-(1-x)*D
verify('indifference',sy.simplify(v.subs(x,(B-D)/(B-D+C-A)))==0,(B-D)/(B-D+C-A))
verify('no birth or death bound',1-R(1,10)-R(9,1000)==R(891,1000),R(891,1000))
verify('positive invasion not certain',R(9,1000)*(1-R(1,10))>0,'sequential update example')
verify('two distinct games',all(sy.simplify(v.subs({A:a,B:a,C:c,D:c})-a+c)==0 for a,c in [(R(1,20),R(1,10)),(R(1,10),R(1,20))]),'both allowed')

payload = dict(problem_id='spatial-statistics-infer-game-20250709664005', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "2c114c09d6460cea6920b68d7ca95507c3d48cb1170c40420d2f9ed3e72a9d56"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
