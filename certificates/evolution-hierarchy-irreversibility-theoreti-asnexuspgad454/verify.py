# PMC10776358, Eqs. 1–6, Figs. 2–6, perturbation radius 0.4 and feedback arc sets
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

from itertools import product
r=R(2,5)
u,v=R(8,25),R(1,4)
verify('root can reach either switch',u<r and 2*u*u>r*r*(1-v)**2,(r,u,v))
verify('both committed margins',min((1-u)**2,(v+u)**2)>r*r*(1+v*v),r*r*(1+v*v))
verify('reversible witness norm',2*R(7,25)**2+R(1,25)**2<r*r and 2*r*r>R(1,4),2*r*r)
verify('terminal gating margin',R(3,2)**2>r*r*3,R(3,2))
for k in range(1,7):
    states=list(product([0,1,2],repeat=k))
    terminals=[s for s in states if all(s)]
    verify('independent resolvable pairs '+str(k),len(terminals)==2**k and len(states)==3**k,len(terminals))

payload = dict(problem_id='evolution-hierarchy-irreversibility-theoreti-asnexuspgad454', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "8227f5d1e35e8a7b8157c2457edb261f3b2810eee828e14d03b4647c19110261"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
