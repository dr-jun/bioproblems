# PMC6482048, HCA methods, three probability functions after the TGFβ, RANKL and BDF equations
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

w,s=sy.symbols('w s',positive=True)
a=1-10/w
b=10/w
verify('complement',sy.simplify(a+b)==1,1)
verify('invalid at negative log one',a.subs(w,1)==-9 and b.subs(w,1)==10,(a.subs(w,1),b.subs(w,1)))
for z in (1,10,20):
    y=min(1,b.subs(w,z))
    verify('clipped '+str(z),0<=1-y<=1 and (z<10 or 1-y==a.subs(w,z)),(1-y,y))
verify('survival cutoff',sy.cancel(1-s*b-(w-10*s)/w)==0,10*s)

payload = dict(problem_id='size-matters-metastatic-cluster-s1153801804164', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "580ec3cbf98ae4986b6dd187194e0c1f0e5a14ca84f24bf76fab87a680404970"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
