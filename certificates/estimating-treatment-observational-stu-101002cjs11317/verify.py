import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

a,b,x,y,p,q,u,v=symbols('a b x y p q u v',positive=True)
check('inverse selection',simplify((a*x/(a*x+b*y)/x)/(b*y/(a*x+b*y)/y)-a/b)==0)
check('odds shift',simplify((p*x/((1-p)*y))/(p/(1-p))-x/y)==0)
check('risk indicator threshold',sum(int(lo<=3<=hi) for lo,hi in [(3,4),(4,6),(1,3)])==2)
check('Cox weighted centering',simplify(a*(x-(a*x+b*y)/(a+b))+b*(y-(a*x+b*y)/(a+b)))==0)
check('stale index',Rational(1,2)*(0-S.Half)+Rational(1,2)*(1-S.Half)==0 and (0-S.Half)!=0)
check('mean balance without independence',S(1+3)/2==2 and {1,3}!={2})
check('nonzero centered second contrast',S((1-2)**2+(3-2)**2)/2!=0)

result = dict(problem_id='estimating-treatment-observational-stu-101002cjs11317', tool="SymPy", source_sha256='b82a2db1468e9a6551ef036c435357415b3e729d2a96872f64d74c1b6336a721',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
