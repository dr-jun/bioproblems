# PMC6389130, five-node model, first three stochastic equations, Fig. 2 and Fig. S2
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

x,h,k,a,d=sy.symbols('x h k a d',positive=True)
P=d*x**3-(h+a)*x**2+d*k*x-h*k
verify('stationary polynomial',sy.cancel(P+(k+x*x)*(h+a*x*x/(k+x*x)-d*x))==0,P)
verify('discriminant',sy.discriminant(P,x)!=0,sy.factor(sy.discriminant(P,x)))
for roots in [(1,2,3),(1,1,2),(1,1,1)]:
    i,j,l=roots
    K=i*j+j*l+i*l
    H=R(i*j*l,K)
    poly=P.subs({k:K,h:H,d:1,a:i+j+l-H})
    verify('multiplicity '+str(roots),sy.expand(poly-(x-i)*(x-j)*(x-l))==0,sy.factor(poly))
verify('fold equation',sy.cancel(sy.diff(d*x**3-(h+a)*x**2+d*k*x-h*k,x).subs(a,(d*x-h)*(k+x*x)/x**2)-(d*x**3-d*k*x+2*h*k)/x)==0,d*x**3-d*k*x+2*h*k)

payload = dict(problem_id='nanog-induced-intermediate-state-s1291801805523', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "9ffadd9254d70be7828bf4ca138edbf362fcf9ab151f9aa84f7183560d23da83"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
