# PMC8341982 · Mathematical model, Eqs. (6a)–(18), Tables 4–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8341982/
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

k1,k2,k3,k4,k5,k6,k7,k8,k9,b,C,T,B=s.symbols('k1 k2 k3 k4 k5 k6 k7 k8 k9 b C T B',positive=True)
x,y,z,d,v,u,r,w=s.symbols('x y z d v u r w')
flux=k1*x*y-(k2+k3)*z
switch=w*(k4*y-k5*d)
transport=k6*x-k7*v
capture=k8*v*u-k9*r
rhs=[b-k3*z-flux-transport,-flux-switch,flux,switch,transport-capture,-capture,capture]
check('DC invariant',sum(rhs[1:4]))
check('TCF invariant',sum(rhs[5:]))
check('total CTNNB1',rhs[0]+rhs[2]+rhs[4]+rhs[6],b-k3*z)
for mode,D,Y in [(0,B,C-b/k3-B),(1,k4*(C-b/k3)/(k4+k5),k5*(C-b/k3)/(k4+k5))]:
    X=(k2+k3)*b/(k1*k3*Y)
    V=k6*X/k7
    sol={x:X,y:Y,z:b/k3,d:D,v:V,u:T*k9/(k9+k8*V),r:T*k8*V/(k9+k8*V),w:mode}
    for j,rate in enumerate(rhs):
        check('switch %d balance %d'%(mode,j+1),rate.xreplace(sol))
    check('DC pool '+str(mode),(y+d+z).xreplace(sol),C)
    check('TCF pool '+str(mode),(u+r).xreplace(sol),T)
    check('discarded term in DC estimate '+str(mode),Y-k2*b/(k1*k3*X),b/(k1*X))
check('OFF K2',R(87*81,22),R(7047,22))
check('ON K2',R(170*17,86),R(1445,43))
check('shuttling ratio change',R(170,145)/R(87,91),R(3094,2523))

payload = dict(problem_id='quantitative-live-imaging-computationa-7554elife66440', tool='SymPy', verified=True,
               source_sha256='e48e04615aa71530d8d34a78b23d37b76b71b822bf579d90a37a29a7715dfd7f', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
