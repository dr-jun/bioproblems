import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

t,a,b,c,d,k,n,x=symbols('t a b c d k n x',positive=True)
check('90 as percent requires scaling',1-90<0 and 1-Rational(90,100)==Rational(1,10))
q=1-exp(-a*t-b)
check('first order derivative',simplify(q.diff(t)-a*(1-q))==0)
check('t90 recovery',simplify(q.subs(t,(log(10)-b)/a)-Rational(9,10))==0)
check('Higuchi inverse on increasing branch',simplify((c*x+d).subs(x,(Rational(9,10)-d)/c)-Rational(9,10))==0)
check('power inversion',simplify(k*((Rational(9,10)/k)**(1/n))**n-Rational(9,10))==0)
check('affine rate need not give affine time',simplify((log(10)/(1+x)).diff(x,2)-2*log(10)/(1+x)**3)==0)
check('percent transform Higuchi',expand(100*(c*sqrt(t)+d)-(100*c*sqrt(t)+100*d))==0)

result = dict(problem_id='electrophoretic-deposition-silk-fibroi-ctmat202103046', tool="SymPy", source_sha256='784b0ed00e681d1a6f00026fe273261ca59418ac6998dee275359cbf6b635860',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
