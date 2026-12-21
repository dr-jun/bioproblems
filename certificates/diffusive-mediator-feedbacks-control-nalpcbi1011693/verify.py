# PMC10796066 · Eqs. 1A–2B, Figs. 1J, 2–4 and S1–S4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10796066/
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

x,y,p,q,j,b,c,d,m=s.symbols('a i Da Di j b c d mode',positive=True)
H=lambda x:x**2/(1+x**2)
check('Hill secant',H(x)-H(y),(x-y)*(x+y)/((1+x**2)*(1+y**2)))
check('global quench',x/2-H(x),x*(x-1)**2/(2*(1+x**2)))
check('slope',H(x).diff(x),2*x/(1+x**2)**2)
check('slope bound',(1+x**2)**2-2*x,(x-1)**2+x**2+x**4)
D=(j-p*m)*(d-q*m)-b*c
check('linearized determinant',D,j*d-b*c-(p*d+q*j)*m+p*q*m*m)
check('band',4*p*q*D,(2*p*q*m-p*d-q*j)**2+4*p*q*(j*d-b*c)-(p*d+q*j)**2)
check('equal diffusion',D.subs(p,q),j*d-b*c-q*m*(j+d)+q**2*m**2)
check('no activator diffusion',D.subs(p,0),j*d-b*c-q*m*j)
check('steady upper bound',1-H(x),1/(1+x**2))

payload = dict(problem_id='diffusive-mediator-feedbacks-control-nalpcbi1011693', tool='SymPy', verified=True,
               source_sha256='33f9185a5614a2cc4a285621f92c67d8d5d3bdfcf1682b37bbbb23bbf215d6cb', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
