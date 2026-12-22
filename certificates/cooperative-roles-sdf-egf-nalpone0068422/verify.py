# PMC3711811 · Figs. 1, 3A, 4 and 5, inline equations e015 and e027 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3711811/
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

A,K,b,h,g,c,y=s.symbols('A K b h g c y',positive=True)
v=A*g/(K+b+h*g)**2
opt=(K+b)/h
check('response derivative',s.diff(v,g),A*(K+b-h*g)/(K+b+h*g)**3)
check('peak',v.subs(g,opt),A/(4*h*(K+b)))
check('loss from peak',v.subs(g,opt)-v,A*(K+b-h*g)**2/(4*h*(K+b)*(K+b+h*g)**2))
check('inverted gradient symmetry',v.subs(g,opt**2/g),v)
check('folded pair inverse',v-v.subs(g,y),A*(g-y)*((K+b)**2-h**2*g*y)/((K+b+h*g)**2*(K+b+h*y)**2))
check('fixed mean slope',s.diff(A*g/(K+c)**2,g),A/(K+c)**2)
check('Fig 3 geometry, zero sink',opt.subs({K:R(592,10),b:0,h:R(9,20)}),R(1184,9))
delta=s.symbols('delta')
f=lambda z:z/(z+K)
check('finite difference of occupied fractions',f(c+delta)-f(c-delta),2*K*delta/((c+K)**2-delta**2))

payload = dict(problem_id='cooperative-roles-sdf-egf-nalpone0068422', tool='SymPy', verified=True,
               source_sha256='3e2a827513dfbc07ab2ee521c962e9954e6aa9b34a1dddabb5896f4a9b0a3565', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
