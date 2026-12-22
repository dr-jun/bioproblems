import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

r,s,g,m,q,d,h,R,c,x,y=symbols('r s g m q d h R c x y',positive=True)
v=2*g*r**2*d/(9*m)
from sympy import pi
f=9*m*q/(2*pi*g*r**2*d)
check('settling ratio derivation',simplify((h/v)/(pi*R**2*h/q)-f/R**2)==0)
check('radius squared scaling',simplify(f.subs({r:2*r,q:3*q,d:2*d})/f)==Rational(3,8))
check('threshold strictness',simplify((h/v-pi*R**2*h/q).subs(R,sqrt(f)))==0)
check('larger particle bound',simplify(sqrt(f.subs(r,15))/sqrt(f.subs(r,10)))==Rational(2,3))
check('concentration size tradeoff',simplify(f.subs({d:d/4,r:2*r})-f)==0)
check('count nonidentification',100*S.Half==200*Rational(1,4)==50)
check('ratio distortion',simplify((x*r/(y*s))/(x/y)-r/s)==0)
check('inverse bias correction',simplify((c*x*r/r)/(c*x*r/r+c*y*s/s)-x/(x+y))==0)
check('zero support',S.Zero*x==S.Zero*y)

result = dict(problem_id='intravchip-vascularized-perfused-micro-17585090ae8721', tool="SymPy", source_sha256='3223c08829cc8f5b7df107392a490168e12eb2df0baf22a68f997e9ffd86e2b2',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
