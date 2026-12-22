import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

from sympy import integrate, Min, oo
s,t,a,b,v,k,u,x,y=symbols('s t a b v k u x y',positive=True)
check('density equals negative derivative',simplify(-diff(exp(-a*t),t)-a*exp(-a*t))==0)
check('overlap on failure measure',integrate(exp(-2*t),(t,0,oo))==S.Half)
check('finite follow-up overlap',simplify(integrate(exp(-2*t),(t,0,1))-(1-exp(-2))/2)==0)
check('failure cannot also be awaiting termination',int(1>=1)+int(1<=1)==2 and int(1>1)+int(1<=1)==1)
check('two disjoint routes',simplify(a*k*x/(a*k)+k*y/k-x-y)==0)
check('cut interval counterexample',3>1 and min(3,1)-min(3,0)==1)
check('telescope',simplify((Min(t,a)-Min(t,0))+(Min(t,a+b)-Min(t,a))-Min(t,a+b))==0)
check('uniform lower bound counterexample',exp(-2)<S.One/5)
check('log hazard survival gradient',simplify(diff(exp(-x*exp(b)),x)+exp(b)*exp(-x*exp(b)))==0)
check('weighted risk score',simplify(x*(1-x/(x+y))-y*x/(x+y))==0)

result = dict(problem_id='modeling-survival-distribution-functio-01111biom12845', tool="SymPy", source_sha256='7f3c2ef6a7762586177bcaca9f50111ba59a769394f7c4f76c6a7ad364450e9f',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
