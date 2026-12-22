# PMC11632605 · Eqs. (2)–(12), (17)–(23) · https://pmc.ncbi.nlm.nih.gov/articles/PMC11632605/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

x,y,K,a,b,A,B,P,t,p,h=s.symbols('x y K a b A B P t p h',positive=True)
occ=lambda x,k:x/(k+x)
T=lambda x:x+A*occ(x,a)+B*occ(x,b)
check('strict slope',s.diff(T(x),x),1+A*a/(a+x)**2+B*b/(b+x)**2)
check('zero total',T(0))
check('pooling',T(x).subs({a:K,b:K}),x+(A+B)*occ(x,K))
check('quadratic form',(x+(A+B)*occ(x,K)-P)*(K+x),x**2+(K+A+B-P)*x-K*P)
check('competitive occupancy',B*x/K/(1+x/K+y/b),B*occ(x,K*(1+y/b)))
check('subtype sign',occ(y,b)-occ(x,a),(a*y-b*x)/((b+y)*(a+x)))
check('printed tissue residual',P-h*(P/(h*occ(p,K)))*occ(t,K),P*K*(p-t)/(p*(K+t)))
check('printed example', (P-P*occ(t,K)/occ(p,K)).subs({P:1,K:1,p:1,t:2}),-R(1,3))
check('repaired tissue balance',P-h*(P/(h*occ(t,K)))*occ(t,K))
check('plasma balance',2-1-2*occ(1,s.Integer(1)))

payload = dict(problem_id='kinetics-endothelin-selective-eta-har20241332388', tool='SymPy', verified=True,
               source_sha256='8e04884b115148f1fc9f3558a68e389237655f7fea58bdb1871ad2d9ba293a78', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
