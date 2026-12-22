# PMC11932321 · Intravitreal injection Fig. 1 and Eqs. (1)–(6)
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


r,d,c,k,mu,x,g,j,a,b,t=s.symbols('r eps C k mu x g J a b t',positive=True)
V=4*s.pi*r**3/3
zero('shrinking shell',s.limit(4*s.pi*((r+d)**3-(r-d)**3)/3,d,0))
zero('ball integral',s.integrate(4*s.pi*c*x**2,(x,0,r))-c*V)
zero('volume in cubic mm',V.subs(r,(Q(150,4)/s.pi)**Q(1,3))-50)
zero('passive dissipation',(-k*g/mu)*g+k*g**2/mu)
test('printed up gradient', (k*g*g/mu).is_positive)
mass=c*V*s.exp(-(a+b)*t)
zero('lumped two exits',s.diff(mass,t)+(a+b)*mass)
zero('split invariance',mass.subs({a:1,b:3})-mass.subs({a:2,b:2}))
zero('two region exchange',(-a-j)+(j-b)+a+b)


payload = dict(problem_id='computer-modeling-bevacizumab-drug-jxphs202412005', source_xml_sha256='d9b610ef653151f60c23c1993ed1d53b8d93aeb7eb9be1b375e71d784c0e48e9',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
