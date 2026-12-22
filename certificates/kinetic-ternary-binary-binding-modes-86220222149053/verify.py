# PMC9724730 · Data analysis, mono- and bi-exponential fits, Figs. 3–5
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


a,b,r,k,t,h=s.symbols('a b r k t h',positive=True)
Y=a*s.exp(-r*t)+b*s.exp(-k*t)
zero('hazard derivative numerator',s.expand(Y*s.diff(Y,t,2)-s.diff(Y,t)**2)-a*b*(r-k)**2*s.exp(-(r+k)*t))
zero('collapse',Y.subs(k,r)-(a+b)*s.exp(-r*t))
zero('residence area',s.integrate(Y,(t,0,s.oo))-a/r-b/k)
zero('half-life',s.exp(-r*s.log(2)/r)-Q(1,2))
zero('sample determinant',(a+b)*(a*r**2+b*k**2)-(a*r+b*k)**2-a*b*(r-k)**2)
for name,on,off,lo,hi in [('FIX',127,7020,5520,5540),('FX',463,258,55,56),('FIX slow',752,373,49,50),('FX ternary',516,293,56,57)]:
    value=100*Q(off,on)
    test(name,lo<value<hi,value)
test('affinity fold',99<Q(7020*463,258*127)<100)


payload = dict(problem_id='kinetic-ternary-binary-binding-modes-86220222149053', source_xml_sha256='ebde741cc175937009c5bf00f2ea0e679f9da66ea4598d929b65d02edfca3e4d',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
