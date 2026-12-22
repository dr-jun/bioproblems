# PMC8577841 · In vivo wound healing assay, day 6, and migration analyses · https://pmc.ncbi.nlm.nih.gov/articles/PMC8577841/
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

a,b,x,y=s.symbols('a b x y',positive=True)
u=s.symbols('u',real=True)
area=s.integrate(2*(b/2)*s.sqrt(1-u*u)*(a/2),(u,-1,1))
check('ellipse by slices',area,s.pi*a*b/4)
check('printed ratio',s.pi*a*b/area,4)
check('relative growth',s.pi*x*y/(s.pi*a*b),(x*y/4)/(a*b/4))
check('circle',area.subs({a:2,b:2}),s.pi)
check('area uncertainty',(a+x)*(b+y)-a*b,a*y+b*x+x*y)

payload = dict(problem_id='spatiotemporal-dynamics-piezo1-localiz-7554elife65415', tool='SymPy', verified=True,
               source_sha256='90370bea562fa100e174358ce487053ec67efa319996e0d674f79c5e6726bc87', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
