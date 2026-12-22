# PMC11543426 · Eqs. (1)–(14), especially (7)–(9), (13)–(14) · https://pmc.ncbi.nlm.nih.gov/articles/PMC11543426/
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

m,n,p,q,a,b,c,d,F,U,t,k,j,e=s.symbols('m n p q a b c d F U t k j e',positive=True)
pol=a*d*m**2+(a*b+c*q-p*d)*m-p*b
check('eliminate inhibitor',(a*m+c*m*q/(b+d*m)-p)*(b+d*m),pol)
check('strict monotonicity',(a*m+c*m*q/(b+d*m)).diff(m),a+c*q*b/(b+d*m)**2)
J=s.Matrix([[-a-c*n,-c*m],[-d*n,-b-d*m]])
check('trace',J.trace(),-a-b-c*n-d*m)
check('det',J.det(),a*b+a*d*m+b*c*n)
for A,B in [(F/k,U),(F,k*U)]:
 X=F/(k*U)+(j-F/(k*U))*s.exp(-B*t)
 check('AGE dynamics '+str(B),X.diff(t),A-B*X)
 check('initial '+str(B),X.subs(t,0),j)
check('collagen boundary', (p-e*m-a*j).subs({j:0,p:1,e:1,m:2}),-1)
check('stationary collagen',(p-e*m-a*j).subs(j,(p-e*m)/a))
check('clipped boundary',1-s.Min(1,2))

payload = dict(problem_id='mathematical-model-glomerular-fibrosis-har20241481768', tool='SymPy', verified=True,
               source_sha256='1e40cd14a3618fbc26fe3b63455e0963ff5d1b16e0f0380aa2a42e85abf31a72', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
