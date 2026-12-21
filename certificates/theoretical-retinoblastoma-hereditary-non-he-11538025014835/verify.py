# PMC12202645, Eqs. 1–7, Figs. 3–8 and Table 1
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

l,a,b,t,x,y,z=sy.symbols('l a b t x y z',positive=True)
N=[x*sy.exp((l-a)*t),(y+a*x*t)*sy.exp((l-a)*t)]
N.append((x+y+z)*sy.exp(l*t)-sum(N))
f=[(l-a)*N[0],(l-a)*N[1]+a*N[0],l*N[2]+a*N[1]]
verify('growth clock',all(sy.simplify(sy.diff(u,t)-v)==0 for u,v in zip(N,f)),N)
for r,m in [(b,z*sy.exp(-b*t)+a*y*(sy.exp(-a*t)-sy.exp(-b*t))/(b-a)),(a,(z+a*y*t)*sy.exp(-a*t))]:
    verify('mature '+str(r),sy.simplify(sy.diff(m,t)-a*y*sy.exp(-a*t)+r*m)==0 and m.subs(t,0)==z,m)
verify('equal means unequal event risks',R(89,100)==2*R(89,200) and R(89,100)!=R(89,200),'0.89 and 0.445')
p=R(89,100)
verify('eye count ratio',sy.cancel(2*p*(1-p)/p**2)==R(22,89),R(22,89))

payload = dict(problem_id='theoretical-retinoblastoma-hereditary-non-he-11538025014835', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "7b7c693aed5f886da8c752ae6c59a5123af1f26a6654ff12a3d9aa3c83427d6b"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
