# PMC6969520 · Main text and Methods, 1+sᵢ=mᵢ/(aᵢ d_T μ), driver types · https://pmc.ncbi.nlm.nih.gov/articles/PMC6969520/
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

a,d,m,t,v,r,u,x,y=s.symbols('a d m t v r u x y',positive=True)
clock=d*m*(t+(1+v)*(a-t))
check('dilution',clock/(a*d*m)-1,v*(a-t)/a)
check('date recovery',a*(1-(clock/(a*d*m)-1)/v),t)
check('two timelines',clock.subs({v:2,t:a/2}),clock.subs({v:4,t:3*a/4}))
check('same burden by division or mutation',(d*(1+v))*m,d*(m*(1+v)))
check('fixed integrated rate',x*r+y*u,u*y+r*x)
check('finite support example',s.exp(-2)*2**2/s.factorial(2),2*s.exp(-2))
check('excess feasibility',s.factor(v*(a-t)/a-v),-v*t/a)

payload = dict(problem_id='revisiting-tumorigenesis-timeline-data-pnas1914589117', tool='SymPy', verified=True,
               source_sha256='410ee0b609a2fe329903405c78f837e3d5263e212fd347f9338c3c67a7d452c2', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
