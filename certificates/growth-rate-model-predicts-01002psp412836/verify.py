# PMC9469692, Results Modeling the intrinsic tumor growth, displayed TGR equation, Figs 1 and 3
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

z,m,a,d,e,h=sy.symbols('z m a d e h',positive=True)
r=sy.symbols('r',real=True)
T=r+(1-r)/(1+z)
verify('response differential',sy.cancel(T.diff(z)-(r-1)/(1+z)**2)==0,T.diff(z))
verify('calibration invariance',sy.cancel((m*a*d)/(m*e)-a*d/e)==0,'only ratio')
verify('inversion',sy.cancel((1-T)/(T-r)-z)==0,z)
for n in (1,2,3):
    u=1/(1+z**n)
    gg=n*z**(n-2)*((n+1)*z**n-(n-1))/(1+z**n)**3
    verify('curvature example',sy.cancel(u.diff(z,2)-gg)==0,n)
for x in [R(1,4),R(2)]:
    gap=(1+1/(1+(2*x)**2))/2-1/(1+x*x)
    verify('equal mean, opposite directions',(gap<0)==(x<1),gap)

payload = dict(problem_id='growth-rate-model-predicts-01002psp412836', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "6e8ef211d046a49ecc139024edbbc06fa80f076fb7f3a3902118ac2e92756e64"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
