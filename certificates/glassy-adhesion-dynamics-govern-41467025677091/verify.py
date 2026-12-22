# PMC12848116 · Equations (1)–(5), model and mean square displacement · https://pmc.ncbi.nlm.nih.gov/articles/PMC12848116/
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

a,b,v,x,F,t,p,q,r,w=s.symbols('a b v x F t p q r w',positive=True)
force=b*x+a*x*s.exp(-a*t/v)
check('strain step (2)',a*force+v*s.diff(force,t),a*b*x)
creep=F/b+(F/(a+b)-F/b)*s.exp(-a*b*t/((a+b)*v))
check('force step (2)',(a+b)*v*s.diff(creep,t)+a*b*creep,a*F)
P=p/(p+q)+(r-p/(p+q))*s.exp(-(p+q)*t)
check('binding (1)',s.diff(P,t),p*(1-P)-q*P)
check('blended velocity (4)',p/(p+q)*w+(1-p/(p+q))*v,(p*w+q*v)/(p+q))
check('fixed-origin mean',[1,4][0]*R(1,2)+2,R(5,2))
check('lag one',((1-0)**2+(2-1)**2)*R(1,2),1)
check('lag two',(2-0)**2,4)
n,j=s.symbols('n j',integer=True,positive=True)
check('finite persistence contrast',s.summation((n+1-j)*j-(n-j)*j,(j,1,n)),n*(n+1)/2)

payload = dict(problem_id='glassy-adhesion-dynamics-govern-41467025677091', tool='SymPy', verified=True,
               source_sha256='61a7a4a0ba91a1c0832b027f30b7abd8069c2f5a0ffd4afa70a676ad4edd6206', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
