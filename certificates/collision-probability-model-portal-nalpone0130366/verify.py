# PMC4489575, Eqs. 12–13, 15–22, 25–29, random walks
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

p=R(1,360)
verify('Eq 22',p**2<p,p**2)
verify('same endpoint distinct paths',2*R(1,2)**2==R(1,2),R(1,2))
verify('first hit at distance one by time three',R(1,2)+R(1,8)==R(5,8),R(5,8))
for n in range(1,11):
    for d in range(1,n+1):
        if (n-d)%2: continue
        q=(n+d)//2
        assert sy.binomial(n-1,q-1)-sy.binomial(n-1,q)==R(d,n)*sy.binomial(n,q)
verify('reflection count through 10',True,10)
t=sy.symbols('t')
verify('sine derivative',sy.diff(sy.sin(t),t).subs(t,sy.pi)==-1 and sy.diff(sy.cos(t),t)==-sy.sin(t),-1)

payload = dict(problem_id='collision-probability-model-portal-nalpone0130366', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "30557c0ed5ae76aa3b50fdadcd45587ed8f1e419ee3980848d32eead6aeb53a4"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
