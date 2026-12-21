# PMC11643224, Eq. 15, Fig. 8 and Eqs. 63–66, incompressible β=0
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

q,u,k=sy.symbols('q u k',positive=True)
G=(q**(-2)+2*q-3)/2+R(2,3)*(q**(-2)-q)
verify('boundary load',sy.cancel(G-(1-q)*(7+7*q-2*q**2)/(6*q**2))==0,sy.factor(G))
verify('strict derivative',sy.simplify(sy.diff(G,q)-(q**3-7)/(3*q**3))==0,sy.diff(G,q))
verify('undeformed',G.subs(q,1)==0,0)
verify('two radii ordering',sy.cancel(G-G.subs(q,u)-(u-q)*(7*(q+u)-2*q**2*u**2)/(6*q**2*u**2))==0,sy.factor(G-G.subs(q,u)))
verify('half squared stretch',G.subs(q,R(1,2))==R(10,3),R(10,3))

payload = dict(problem_id='chemomechanical-regulation-growing-tis-pmid39679269', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "46b7c8add7c577a40f2f60b45f136e73dd24c29a81358378f77de4c81f0df489"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
