# PMC9610229 · Eqs. 1–4, Figs. 4–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9610229/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, expected=0):
    difference = s.factor(value - expected)
    if difference != 0:
        raise AssertionError((name, difference))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

A,L,D,k,C,t,W,z=s.symbols('A L D k C t W z',positive=True)
J=D*k*C/L;M=A*J*t
check('constant flux',s.diff(M,t),A*J)
check('zero initial mass',M.subs(t,0))
check('unit area normalization',M/A,J*t)
check('two unit areas', (M-J*t).subs({A:2,L:1,D:1,k:1,C:1,t:1}),1)
check('identical Dk',M.subs({D:z*D,k:k/z},simultaneous=True),M)
check('depletion crossing',M.subs(t,W/(A*J)),W)
check('mass at twice depletion time',M.subs(t,2*W/(A*J)),2*W)
for x,sign in [(A,1),(L,-1),(C,1),(t,1)]:
    check('fixed product log sensitivity '+str(x),x*M.diff(x)/M,sign)
check('regression adjusted sensitivity',1-R('0.9067'),R(933,10000))
check('slope ratio',M.subs({A:2*A,L:3*L},simultaneous=True)/M,R(2,3))

payload = dict(problem_id='reservoir-style-polymeric-drug-3390ph15101226', tool='SymPy', verified=True,
               source_sha256='f7f594e0c58f759e2eb290f2eda2b51d891d64a3cd775f6b5f28fea4e1e25f14', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
