# PMC3039627 · Electric field model and Appendix, Eq 1–2 and component derivations · https://pmc-oa-opendata.s3.amazonaws.com/PMC3039627.1/PMC3039627.1.xml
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

x,y,c,h=s.symbols('x y c h',positive=True)
a=(x-c)**2+y*y
b=(x+c)**2+y*y
X=(x-c)/a-(x+c)/b
Y=y/a-y/b
check('horizontal',X,2*c*(x*x-y*y-c*c)/(a*b))
check('vertical',Y,4*c*x*y/(a*b))
check('modulus',X**2+Y**2,4*c**2/(a*b))
check('center',X.subs({x:0,y:0}),-2/c)
check('axis',X.subs(y,0),2*c/(x*x-c*c))
check('off axis',X.subs(x,0),-2*c/(y*y+c*c))
check('divergence',X.diff(x)+Y.diff(y))
check('curl',X.diff(y)-Y.diff(x))
check('saddle',a*b,(x*x+y*y)**2+2*c*c*(y*y-x*x)+c**4)
check('sensitivity',s.diff(-2*c/(x*x-c*c),x),4*c*x/(x*x-c*c)**2)

payload = dict(problem_id='osteoblastic-differentiation-stress-re-1861475925x109', tool='SymPy', verified=True,
               source_sha256='1a55c8b34e91203d4fed1d0e449d8ed6c444688f6499a551a454c0ba8fe058a9', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
