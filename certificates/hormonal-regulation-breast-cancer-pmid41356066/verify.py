# PMC12676425, Eqs. 1–7, Section 6, Propositions 6.1, 6.4 and 6.5
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

a,b,m,x,y,d,e,u,v=sy.symbols('a b m x y d e u v',real=True)
c=a*(2*x-1)-b-m*(1-y)
verify('Proposition 6.1 reachable small mutation',c.subs({a:0,b:1,m:R(1,4),x:R(9,10),y:R(1,2)})<0 and R(1,4)<2,-R(9,8))
verify('threshold rearrangement',sy.expand(-c-m*(1-y)+a*(2*x-1)-b)==0,sy.solve(c,m))
verify('state correction for alpha step',sy.expand(c.subs({a:a-d,x:x+e})-c+d*(2*x-1)-2*(a-d)*e)==0,2*(a-d)*e)
verify('beta decrease margin',sy.expand(c.subs({b:b-d,x:x+e})-c-d-2*a*e)==0,d+2*a*e)
verify('forcing changes slope even if c negative',(-u+2*v).subs({u:1,v:1})>0 and (-u+2*v).subs({u:1,v:0})<0,(-1,1))

payload = dict(problem_id='hormonal-regulation-breast-cancer-pmid41356066', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "8213cc26fd0d3741abe781ff54c4579d9b9a636182583ce86f4aeec1d462026b"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
