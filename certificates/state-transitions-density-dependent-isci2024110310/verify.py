# PMC11269952 · Methods, Eqs. 1–20 and subsequent multi-population models · https://pmc.ncbi.nlm.nih.gov/articles/PMC11269952/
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

m,r,q,a,b,c,d,h,k,z=s.symbols('m r q a b c d h k z')
e=1-m
def flow(g,v,u,w):
    return m*e*(g-v)-m*u+e*w
g=r*(1-a*e);v=q*(1-b*m);u=c*(1-d*m);w=h*(1+k*m)
F=flow(g,v,u,w)
check('degree',s.degree(F,m),3)
check('at zero',F.subs(m,0),h)
check('at one',F.subs(m,1),-c*(1-d))
check('Eq 4 corrected quotient',q*e-e*(r*m+q*e),-flow(r,q,0,0))
check('Eq 4 printed minus corrected',(q*e-e*(r*e+q*m))-(q*e-e*(r*m+q*e)),e*(r-q)*(m-e))
check('Eq 4 difference at pure E',(e*(r-q)*(m-e)).subs({r:2,q:1,m:0}),-1)
A,B=s.symbols('A B')
leak=m*g+e*v-(m*r*(1-A*e)+e*q*(1-B*m))
check('Eqs 11-12 total',leak,m*e*(r*(A-a)+q*(B-b)))
check('Eqs 11-12 witness',leak.subs({r:1,q:1,A:1,B:0,a:0,b:0,m:R(1,2)}),R(1,4))
check('Eqs 11-12 aligned',leak.subs({A:a,B:b}))
check('Eq 20 printed total',flow(r,q,u,w)+(q-w)*e+u*m-(r*m+q*e)*m,(e-m)*(r*m+q*e))
check('Eq 20 witness',((e-m)*(r*m+q*e)).subs({r:1,q:1,m:0}),1)
check('corrected conservation',flow(r,q,u,w)+(q-w)*e+u*m-(r*m+q*e)*e)
check('general indistinguishability',flow(g+z,v,u+e*z,w),F)
check('within Eq 19 parameters',flow(2,1,2*(1-m/2),1+m),flow(1,1,1,1+m))
check('Eqs 9-10 odds identifiability',s.expand(flow(r,q,c,h)).coeff(m,2),q-r)
check('Eq 19 quadratic coefficient',s.expand(flow(r,q,u,w)).coeff(m,2),q-r+c*d-h*k)

payload = dict(problem_id='state-transitions-density-dependent-isci2024110310', tool='SymPy', verified=True,
               source_sha256='a427f9b8b62288e912cb53c57a9ef6f29a5158bba9f8a25021405e537b47c435', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
