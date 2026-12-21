# arXiv:1904.00088, CI1, CR1, BPRW3, CIapprox, CRapprox, Methods right boundary
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

t,b,x,y,p=sy.symbols('t b x y p',real=True)
verify('normalization',sy.integrate(b*sy.cos(t),(t,-sy.pi,sy.pi))==0,'bias has zero mass')
verify('first harmonic',sy.integrate(b*sy.cos(t)**2,(t,-sy.pi,sy.pi))==sy.pi*b,sy.pi*b)
verify('transverse',sy.integrate(b*sy.cos(t)*sy.sin(t),(t,-sy.pi,sy.pi))==0,0)
for sign in (1,-1):
    verify('cone',sy.expand(1-y-sign*(x-x*y)-(1-y)*(1-sign*x))==0,sign)
for c,h in [(R(3,5),R(4,5)),(0,1),(-1,0),(1,0)]:
    for d,k in [(R(3,5),R(4,5)),(1,0)]:
        a=sy.Matrix([c*d-h*k,h*d+c*k]);z=sy.Matrix([c*d+h*k,h*d-c*k])
        verify('two exact steps',a.dot(a)==z.dot(z)==1 and a+z==2*d*sy.Matrix([c,h]),(c,d))

payload = dict(problem_id='physical-constraints-accuracy-persiste-190400088', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "0871d6138232dca39a0517818734868e4f04065569a06f3cbd513ce34b0318e5"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
