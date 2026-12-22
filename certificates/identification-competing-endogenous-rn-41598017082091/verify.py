# PMC5552881 · Statistical significance of span, successive distances and evenness of MREs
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


n=s.Symbol('n',positive=True)
def centered(k,l):
    return s.factor(sum(s.binomial(k,i)*s.binomial(l,j)*(-1/(n+1))**(k+l-i-j)*s.factorial(i)*s.factorial(j)/s.rf(n+1,i+j) for i in range(k+1) for j in range(l+1)))
E=centered(2,0)
V=s.factor(centered(4,0)-E**2)
C=s.factor(centered(2,2)-E**2)
W=s.factor((V+(n-2)*C)/(n-1))
zero('mean',E-n/(n+1)**2/(n+2))
zero('variance',V-4*n*(2*n**3+2*n**2-3*n+3)/(n+1)**4/(n+2)**2/(n+3)/(n+4))
zero('mean variance',W-4*(n**2+2*n-1)/(n+1)**4/(n+2)**2/(n+3))
zero('asymptotic variance',s.limit(n**5*W,n,s.oo)-4)
zero('normalization error',s.limit((n-2)**2*E**2/((n-1)*V*n),n,s.oo)-Q(1,8))
zero('shrinking noise',s.limit(W/((n-1)*V),n,s.oo))
z,x,y=s.symbols('z x y',positive=True)
zero('range density',s.expand(s.diff(n*(1-z)*z**(n-1)+z**n,z)-n*(n-1)*(1-z)*z**(n-2)))
a,b=s.symbols('a b')
zero('three positions',s.integrate(6*(1-x-y),(x,0,a),(y,0,b))-6*a*b*(1-(a+b)/2))
test('dependent example',C.subs(n,4)<0,C.subs(n,4))
for r in [2,5,12]:
    test('count normalization '+str(r),sum(s.binomial(5,i)*s.binomial(7,r-i) for i in range(6))==s.binomial(12,r))


payload = dict(problem_id='identification-competing-endogenous-rn-41598017082091', source_xml_sha256='261901ef31643c5a6dbc1f0714180203cd26f2fcec292418dc645674b5435b67',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
