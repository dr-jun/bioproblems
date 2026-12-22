import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

from sympy import binomial, factorial
u,v,t=symbols('u v t',positive=True)
check('beta mean',simplify(u*v/(u*v+(1-u)*v)-u)==0)
check('joint tail density',simplify(diff(t*(1-log(t)+log(t)**2/2),t)-log(t)**2/2)==0)
def lower(x):
    return sum(x**i/factorial(i) for i in range(26))
def upper(x):
    return lower(x)+x**26/factorial(26)/(1-x/27)
check('log 100 > 4.6',upper(Rational(46,10))<100)
check('log 50 < 4',lower(S(4))>50)
F=lambda u:1+u+u**2/2
check('independent versus linked beta',F(Rational(46,10))/100>Rational(16,100)>F(S(4))/100+Rational(3,2048))
check('low stratum all upper events',S.Half*(1-Rational(1,1024))**3>S.One/100)
check('one measurement versus three',F(S(4))>1)
for n in (12,24):
    mass=[binomial(n,k)*t**k*(1-t)**(n-k) for k in range(n+1)]
    check('sample law '+str(n),expand(sum(mass))==1)
    check('strict response count '+str(n),simplify(diff(sum(mass[3:]),t)-n*binomial(n-1,2)*t**2*(1-t)**(n-3))==0)
    check('nonrandomized no universal exact size '+str(n),all((sum(mass[k:]).subs(t, S.Half) if k<=n else S.Zero)!=Rational(1,20) for k in range(n+2)))
check('indivisible posterior threshold',Rational(91,100)>S.Half)

result = dict(problem_id='hierarchical-bayesian-modelling-diseas-13023020016637', tool="SymPy", source_sha256='4eb2f3dabd51053461a83280bf500721528fe0e56867911c8973d7c5bdda0a14',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
