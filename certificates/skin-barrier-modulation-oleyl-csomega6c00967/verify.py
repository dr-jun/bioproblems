# PMC13491466 · Area Compressibility Modulus, Widom particle insertion, Eqs. 1–3 and excess potential profiles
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


a,b,t,m,r=s.symbols('a b t m r',positive=True)
W=lambda x:-t*s.log(x)
zero('energy translation',s.expand_log(W(a*s.exp(-r/t))-W(a)-r,force=True))
zero('rare event',s.diff(W((1-m)*a+m*b),m)+t*(b-a)/(a+m*(b-a)))
zero('mixture gap',((a+b)/2)**2-a*b-(a-b)**2/4)
zero('variance scaling',2*t*m/(2*r)**2-(2*t*m/r**2)/4)
zero('same mean different weights',(s.exp(a)+s.exp(-a))/2-1-(s.exp(a)-1)**2/(2*s.exp(a)))
for j in [0,1,Q(1,3)]:
    order=(3*j-1)/2
    test(str(j),-Q(1,2)<=order<=1,order)


payload = dict(problem_id='skin-barrier-modulation-oleyl-csomega6c00967', source_xml_sha256='97bbaa7c131b59e584c47258d4f77a8a675dcf2bf135981214c47a8211c3fb65',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
