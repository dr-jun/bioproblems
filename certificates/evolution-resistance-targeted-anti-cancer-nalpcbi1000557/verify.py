# PMC2766072 · Stochastic process, Eqs. 1–19 and Figs. 6–10 · https://pmc.ncbi.nlm.nih.gov/articles/PMC2766072/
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

b,d,u,e,x,y,t=s.symbols('b d u e x y t',real=True)
a=b*(1-u)
l=b+d-b*u*e
F=lambda v:a*v**2-l*v+d
check('first event',F(x),d+b*((1-u)*x*x+u*e*x)-(b+d)*x)
check('unique subunit root',(1-x)*F(y)+(y-1)*F(x),(x-y)*(a*(1-x)*(1-y)+b*u*(1-e)))
check('exact continuous counterweight',F((5-s.sqrt(13))/2).subs({b:2,d:3,u:R(1,2),e:0}))
check('reverse generator',((-l*x+d*y)*y+a*x*x)/y**2,F(x/y))
m,n,p,q,g,h=s.symbols('m n p q g h')
check('period fixed point',((m*x+n)/(p*x+q)-x)*(p*x+q),-(p*x*x+(q-m)*x-n))
check('pulse order',m+g*n-(n+h*m),m*(1-h)-n*(1-g))
check('critical exposure',s.limit((s.exp(x*t)-1)/x,x,0),t)
check('geometric period', (m+g*n)/(1-g*h)*(1-g*h),m+g*n)
check('survival first derivative',s.diff(1-s.exp(-x*u*(1-e)),x),u*(1-e)*s.exp(-x*u*(1-e)))

payload = dict(problem_id='evolution-resistance-targeted-anti-cancer-nalpcbi1000557', tool='SymPy', verified=True,
               source_sha256='3c2fece974f5efadbb70867ac78b62930901703708d1d9f8e04ba2de8e3fcde2', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
