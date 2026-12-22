# PMC5430816 · Methods, Hill survival equation and EC50 classification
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


x,k,n=s.symbols('x k n',positive=True)
H,L=s.symbols('H L',real=True)
S=L+(H-L)/(1+(x/k)**(-n))
zero('midpoint',S.subs(x,k)-(H+L)/2)
zero('printed slope',s.diff(S,x)-(H-L)*n*(x/k)**(-n)/(x*(1+(x/k)**(-n))**2))
a,b=1/(1+x),1/(1+(x/2)**2)
zero('crossing factor',(a-b)*(1+x)*(4+x**2)-x*(x-4))
for d in [Q(1,4),1,2,3,4,5,10]:
    zero('order '+str(d),s.sign((a-b).subs(x,d))-s.sign(d-4))
zero('two sequential survival factors',a*b-b*a)
test('state dependent reversal',Q(1,2)*Q(1,4)<Q(1,4)*Q(3,4))


payload = dict(problem_id='collateral-sensitivity-networks-reveal-41598017007918', source_xml_sha256='4e18fdeacba00802c8a36adcce383f465616eac0048031849129b4fb425ff10b',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
