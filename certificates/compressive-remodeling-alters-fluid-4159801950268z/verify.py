# PMC6868165 · Eqs. (1)–(6), relaxation spectrum, Yeoh model and fluid transport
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


x,u,v,a,b,c=s.symbols('x u v a b c',positive=True)
W=lambda z:a*z+b*z**2+c*z**3
zero('Yeoh tangent',s.diff(W(x),x)-a-2*b*x-3*c*x**2)
zero('difference',W(x+u)-W(x)-u*(a+b*(2*x+u)+c*(3*x**2+3*x*u+u**2)))
f=lambda i: (Q(1,4)**i+Q(3,4)**i)/2
for i in range(3):
    zero('spectrum sample '+str(i),f(i)-Q(1,2)**i-(Q(1,16) if i==2 else 0))
zero('variance',x*u**2+(1-x)*v**2-(x*u+(1-x)*v)**2-x*(1-x)*(u-v)**2)
for n in [1,2,3,4]:
    # Two positive finite spectra extremizing an alternating finite difference.
    moment=lambda i:sum((-1)**j*s.binomial(n+1,j)*Q(j+1,n+3)**i for j in range(n+2))
    test('indistinguishable through '+str(n),all(moment(i)==0 for i in range(n+1)) and moment(n+1)!=0)


payload = dict(problem_id='compressive-remodeling-alters-fluid-4159801950268z', source_xml_sha256='989c90c890c62c8d948ffa4b092c43da3a8932784644d402fb096b443d653fa6',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
