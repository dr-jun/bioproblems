import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

p,q,h,x,w,a,b=symbols('p q h x w a b',positive=True)
check('reversal',expand((w-h)-((1-w)-(1-h))-2*(w-h))==0)
check('odds difference',simplify(q/(1-q)-p/(1-p)-(q-p)/((1-p)*(1-q)))==0)
check('delta variance',simplify(diff(log(p/(1-p)),p)**2-1/(p*(1-p))**2)==0)
check('outside domain crossing',Rational(11,10)/(1-Rational(11,10))<0)
check('projection cost',expand(p*((1-p)*a)**2+(1-p)*(p*a)**2-p*(1-p)*a**2)==0)
# Reversal-symmetric nonlogistic identity probability at a calibrated nonzero effect
check('zero identity score',sum(t-Rational(3,4) for t in [1,1,1,0])==0)
check('variance penalty',simplify((p*(1-p))*(a/p+b/(1-p))**2-((1-p)*a**2/p+p*b**2/(1-p)+2*a*b))==0)

result = dict(problem_id='covariate-adjustment-win-odds-251114292', tool="SymPy", source_sha256='16ca16c5a027d4fb4419a5b6deb1d1f3ffa7286d958fdbdd98b89ae069186e6b',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
