# PMC5052131 · Graphical and Statistical Analysis, Results Fig. 3 and lineage sharing analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC5052131/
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

p,q,r,N=s.symbols('p q r N')
check('exactly two plus all gives pairs',p*q*(1-r)+q*r*(1-p)+r*p*(1-q)+3*p*q*r,p*q+q*r+r*p)
check('inclusion exclusion',1-(1-p)*(1-q)*(1-r),p+q+r-p*q-q*r-r*p+p*q*r)
for d,mode in [(2,6),(3,1)]:
    a=R(1,4)**d
    w=[s.binomial(100,j)*a**j*(1-a)**(100-j) for j in range(101)]
    check('normalization '+str(d),sum(w),1)
    check('expectation '+str(d),sum(i*t for i,t in enumerate(w)),100*a)
    check('unique mode '+str(d),[i for i,t in enumerate(w) if t==max(w)]==[mode] and s.Integer(1) or s.Integer(0),1)
    check('zero count '+str(d),w[0],(1-a)**100)
check('common origin inverse',N*p*q*N*p*r*N*q*r/(N*p*q*r)**2,N)

payload = dict(problem_id='genetic-tagging-during-human-mesoderm-101002stem2351', tool='SymPy', verified=True,
               source_sha256='41323134067b49ca5a3e8add2d867105badc0f62ccc97eac8b03feeb6af364a9', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
