# PMC7820336 · Eqs. (1)–(11), Figs. 6, 9–10 and Conclusion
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


u,d,mu,rho,z=s.symbols('u d mu rho z',positive=True)
cd=24/u*(1+Q(15,100)*u**Q(678,1000))
tau=4*rho*d**2/(3*mu*cd*u)
zero('regularized response',tau-rho*d**2/(18*mu*(1+Q(3,20)*u**Q(339,500))))
zero('zero slip limit',s.limit(tau,u,0)-rho*d**2/(18*mu))
def purity(a,b):
    return a*z/(a*z+b*(1-z))
zero('contrast',(purity(85,18)-purity(76,40))*(18+67*z)*(40+36*z)-2032*z*(1-z))
for a,b in [(76,40),(85,18)]:
    t=Q(b,a+b)
    zero('majority '+str(a),purity(a,b).subs(z,t)-Q(1,2))
    zero('one percent '+str(a),purity(a,b).subs(z,Q(1,100))-Q(a,a+99*b))
    zero('pure '+str(a),purity(a,b).subs(z,1)-1)


payload = dict(problem_id='cancer-cell-enrichment-centrifugal-microflui-41598021816612', source_xml_sha256='5c9a40bf9c594318c0a1538f8af8cd57afa1ad373bca7f869b5d767ab7657904',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
