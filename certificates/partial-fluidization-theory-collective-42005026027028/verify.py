# PMC13518239 · Eqs. (4)–(7), Fig. 1 and 1D channel boundary conditions · https://pmc.ncbi.nlm.nih.gov/articles/PMC13518239/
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

y,l,A,f,u,eta,g,d,r,q,h=s.symbols('y l A f u eta g d r q h',positive=True)
sig=-f*s.sinh(A*y)/(A*s.cosh(A*l))
v=(f+sig.diff(y))/eta
check('wall no slip',v.subs(y,l))
check('stress equation',sig.diff(y,2),A**2*sig)
check('transfer',(u*v.diff(y)/2-sig).subs(u,2*eta/A**2))
check('wall scale',s.simplify(-sig.subs(y,l)-f*s.tanh(A*l)/A))
check('solid boundary',(-f*y).diff(y)+f)
H=g*r*(1-r)*(r-d)
for root,val in [(0,-g*d),(1,g*(d-1)),(d,g*d*(1-d))]:
 check('local stability '+str(root),H.diff(r).subs(r,root),val)
check('phase bias',s.integrate(H,(r,0,1)),g*(1-2*d)/12)
check('front',g*r*(1-r)*(1-2*r)/2+H,g*(1-2*d)*r*(1-r)/2)
check('Neumann mean stress',s.integrate(f*y,(y,0,l))/l,f*l/2)

payload = dict(problem_id='partial-fluidization-theory-collective-42005026027028', tool='SymPy', verified=True,
               source_sha256='d30806b2c463781fc37c5439f2851188356af58a54352a6739e71150e55ad183', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
