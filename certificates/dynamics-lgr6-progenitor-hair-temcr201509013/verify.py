# PMC4649262, Fig. 2E and Supplemental Experimental Procedures, Simulation strategy for IFE–PSU color correlation
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

r,L,m,p,z=sy.symbols('r L mu p z',positive=True)
g=(1+r*(1-z))**(-L/r)
F=sy.exp(m*(g-1))
for name,f,M,V in [('per PSU',g,L,L*(1+r)),('neighborhood',F,m*L,m*L*(1+r+L))]:
    mean=sy.diff(f,z).subs(z,1)
    var=sy.diff(f,z,2).subs(z,1)+mean-mean**2
    verify(name,sy.simplify(mean-M)==sy.simplify(var-V)==0,(mean,sy.factor(var)))
A=F.subs(z,0); B=F.subs(z,1-p)
verify('three observed classes',sy.simplify((1-B)+(B-A)+A)==1,(1-B,B-A,A))
verify('Poisson limit',sy.simplify(sy.limit(g.subs(z,1-p),r,0,dir='+')-sy.exp(-p*L))==0,sy.exp(-p*L))

payload = dict(problem_id='dynamics-lgr6-progenitor-hair-temcr201509013', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "acfab54d3dcc527889311a7c02f761a675b953ca005b5184cade7405803efae9"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
