# PMC6636319 · Clonogenic assay, multitarget survival equation, Fig. 4, Table 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6636319/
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

x,n,d=s.symbols('x n d',positive=True)
check('tail slope at zero',s.diff(1-(1-x)**n,x).subs(x,0),n)
check('unit intercept',n*s.exp(-d*s.log(n)/d),1)
check('cell fraction calibration',R(40,100)/(R(80,100)),R(1,2))
for j,(D,N,S,Q) in enumerate([(920,4434,414,4079),(835,3282,270,2742),(826,2905,236,2398),(1683,2027,458,3411),(1268,2012,240,2492),(1184,1921,215,2275)]):
    check('intercept mismatch lower bound '+str(j),int(bool(1+R(Q,D)>R(N,1000))),1)
    if j<3:continue
    t=R(4000,2*D-1)
    up=sum(t**i/s.factorial(i) for i in range(12))+t**12/s.factorial(12)/(1-t/13)
    m=2 if j<5 else R(3,2)
    check('rounded exponent '+str(j),int(bool(R(2*N-1,2000)>m)),1)
    check('SF2 residual sign '+str(j),int(bool((1-1/up)**(2*m)<(1-R(2*S+1,2000))**2)),1)

payload = dict(problem_id='stanniocalcin-stc2-expression-promotes-147cmars197607', tool='SymPy', verified=True,
               source_sha256='276bcfdc0c52ec7aec449afaa57ddd0ac9d18dc70fcecceb7c1737a304d707c5', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
