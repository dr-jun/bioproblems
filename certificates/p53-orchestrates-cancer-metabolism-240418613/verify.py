# arXiv:2404.18613, Mathematical framework labels 20–33 and Fig 7
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

h,g,l,i,b,t,n,z,v,w,u,e=sy.symbols('h g l i b t n z v w u e')
# fluxes in 23–33: h phosphorylation, g glycolysis, l lactate,
# i import, b PDH, t TCA, n shuttle, z NADH oxidation, v FADH oxidation.
eqs=[h-g-e,2*g-l-i,i-b,b-t,2*g-l-n,b+3*t+n-z,t-v,2*w-z-v,-h+3*g+t+R(5,2)*z+R(3,2)*v-u]
sol=sy.solve(eqs,[h,i,b,n,z,v,w,u,l],dict=True)[0]
verify('oxygen',sol[w]==3*t,sol)
verify('lactate',sol[l]==2*g-t,sol[l])
verify('net ATP',sy.expand(sol[u]-2*g-15*t+e)==0,sol[u])
verify('eliminate TCA',sy.expand(sol[u]-2*g-5*sol[w]+e)==0,sol[u])

payload = dict(problem_id='p53-orchestrates-cancer-metabolism-240418613', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "283414bfc70d9a55317e9cdf9485b902eef7a0250869c3fea5a2842dc040ae1a"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
