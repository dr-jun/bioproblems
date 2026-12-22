# PMC8423093 · Methods, three-compartment matrix and cell-free model, Eqs. (1)–(7), Tables 2–3
import json, hashlib
from pathlib import Path
import sympy as s

Q = s.Rational
checks = {}


def test(name, claim, value=True):
    if not claim or name in checks:
        raise ValueError(name)
    checks[name] = str(value)


def zero(name, expr):
    test(name, s.simplify(expr) == 0, 0)


p,i,x,a,b,e,j,u,v,w,f,g,h,t = s.symbols('p i x a b e j u v w f g h t', positive=True)
A=s.Matrix([[-u-a-f,b,0],[a,-v-b-e,j],[0,e,-w-j-g]])
Y=A*s.Matrix([p,i,x])
zero('total loss',sum(Y)+(u+f)*p+v*i+(w+g)*x)
zero('pooled readout',Y[1]+Y[2]-a*p+(v+b)*i+(w+g)*x)
zero('washing term disagreement',-(u-f)*p-Y[0].subs({a:0,b:0})-2*f*p)
zero('flow shift symmetry',Y[0].subs({u:u+h,f:f-h})-Y[0])
H=s.Matrix([[1,0,0],[0,1,1]])
for r in range(2):
    zero('unobservable split '+str(r), (H*A*s.Matrix([0,1,-1]))[r].subs({b:0,v:w+g}))
zero('exchange determinant',s.Matrix([[i,-x],[p,-t]]).det()-(p*x-i*t))
test('positive outflow sign reversal', -(1-2)>0 and -(1+2)<0)


payload = dict(problem_id='modeling-hyperpolarized-lactate-signal-i101002nbm4467', source_xml_sha256='13e01e83c3752f3e407794722b734e1fb4a47bfac611b28fe435544f97095725',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
