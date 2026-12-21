# PMC4711806 · Fig. 1, RD and TLK models, Eqs. 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4711806/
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

x,y,a,b,c,r,l,m,f,g,h,p,q,t=s.symbols('x y a b c r l m f g h p q t')
rd=a*r-(l+p*r)*x+b*r-(m+q*r)*y+p*r*x+c*r+q*r*y
check('RD total',rd,(a+b+c)*r-l*x-m*y)
tlk=a*r-(l+p)*x-(f*x+h*y)*x+b*r-(m+q)*y-(g*y+h*x)*y+c*r+p*x+q*y
check('TLK total',tlk,(a+b+c)*r-l*x-m*y-f*x**2-2*h*x*y-g*y**2)
check('symmetric TLK',tlk.subs({m:l,g:f,h:f}),(a+b+c)*r-l*(x+y)-f*(x+y)**2)
z=c*s.exp(-a*(m-r)*t)
w=(m-r*z)/(1-z)
check('constant interval Riccati equation',s.diff(w,t),-a*(w-m)*(w-r))
check('rate effect under dose clock',s.diff(a-(p+l/r)*x,r),l*x/r**2)

payload = dict(problem_id='mechanistic-modeling-dose-dose-nalpone0146407', tool='SymPy', verified=True,
               source_sha256='312f005a2987a6acdf4bad285ce6eb9313d595d9bb30ce32e459096431c44daf', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
