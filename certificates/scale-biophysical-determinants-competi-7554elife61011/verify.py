# PMC8137148, Fig. 1 supplement 5, Fig. 6 and Methods on biochemical competition, n=3
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

p,q,a=sy.symbols('p q a',positive=True)
f=lambda x:x**3/(a+x**3)
d=sy.diff(f(p),p)
verify('contact curvature',sy.cancel(sy.diff(d,p)-6*a*p*(a-2*p**3)/(a+p**3)**3)==0,sy.factor(sy.diff(d,p)))
verify('upper supporting line',sy.cancel(p*d-f(p)-p**3*(2*a-p**3)/(a+p**3)**2)==0,2*a)
A=q**2*(q**2+2*q+3)/(2*q+1)
verify('lower tangent',sy.cancel((d.subs(p,q)*(1-q)+f(q)-f(1)).subs(a,A))==0,A)
verify('unique contact',sy.cancel(sy.diff(A,q)-6*q*(q+1)*(q*q+q+1)/(2*q+1)**2)==0 or all(c>0 for c in sy.Poly(sy.fraction(sy.factor(sy.diff(A,q)))[0]/q,q).all_coeffs()),sy.factor(sy.diff(A,q)))
for m in (R(1,10),R(4,5)):
    H=lambda x:f(x).subs(a,R(1,8))
    verify('equal mean '+str(m),(H(m)<m*H(1))==(m==R(1,10)),(H(m),m*H(1)))

payload = dict(problem_id='scale-biophysical-determinants-competi-7554elife61011', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "8e5d2ca6aee32bfe99075ea37095b40fedf8182a62de5997a5739092a0c301d8"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
