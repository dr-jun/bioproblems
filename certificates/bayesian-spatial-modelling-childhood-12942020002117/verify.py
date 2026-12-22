# PMC7165384 · Spatial model, expected counts and posterior variance ratio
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


a,b,c=s.symbols('a b c',positive=True)
z=s.symbols('z')
zero('fraction changes', (a+c)/(a+b+c)-a/(a+b)-b*c/((a+b+c)*(a+b)))
zero('effect of covariance',a/(a+b)-a/(a+b+2*z)-2*a*z/((a+b)*(a+b+2*z)))
zero('intensity cancellation',a*s.exp(b+z)-a*s.exp(c)*s.exp((b-c)+z))
v=s.Matrix([-1,0,1])
var=lambda w:sum((t-sum(w)/len(w))**2 for t in w)/len(w)
zero('field variance',var(v)-Q(2,3))
for j in [0,Q(1,4),Q(1,2),1]:
 x=j*v
 e=(1-j)*v
 test('same surface '+str(j), x+e==v)
 zero('fraction '+str(j),var(x)/(var(x)+var(e))-j**2/(j**2+(1-j)**2))
zero('covarying total',var(2*v)-4*var(v))
zero('cancellation',var(v+(-v)))


payload = dict(problem_id='bayesian-spatial-modelling-childhood-12942020002117', source_xml_sha256='7e556328d8d9ccd256296d00d225a172a324fef5f7a96b2c84880d33300747b1',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
